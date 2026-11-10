module

public import BorrowCheck.LLBC.Proofs.Sim.Operand.Preservation
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelectedCycles
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Preservation
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.WeakWellFormed.held {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {vs : List Value} (h : (Env.consAnonList vs.reverse Ω).WeakWellFormed D Δ Γ)
    {v : Value} (hv : v ∈ vs) : v.WeakWellFormed D Δ := by
  have hmem : v ∈ vs.reverse := by simpa only [List.mem_reverse] using hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  exact h.read ((consAnonList_envRead_get hi).mpr (.base rfl rfl))

namespace WeakOperands

private def succPath (π : Path) : Path := ⟨π.pos + 1, π.projs⟩
private def predPath (π : Path) : Path := ⟨π.pos - 1, π.projs⟩

private theorem succPath_injective : Function.Injective succPath := by
  intro π ρ h
  cases π
  cases ρ
  simpa [succPath, Path.mk.injEq] using h

private theorem read_succ {Ω : Env} {v u : Value} {π : Path}
    (h : EnvRead Ω π u) : EnvRead (Env.consAnon v Ω) (succPath π) u := by
  exact consAnon_envRead_succ.mpr h

private theorem read_lit_tail {Ω : Env} {lv : Literal} {u : Value} {π : Path}
    {q : Option (SymbolicId × Bool)}
    (h : EnvRead (Env.consAnon (.lit q lv) Ω) π u) (hn : u ≠ .lit q lv) :
    ∃ ρ, π = succPath ρ ∧ EnvRead Ω ρ u := by
  obtain ⟨i, P⟩ := π
  cases i with
  | zero =>
      have hr := consAnon_envRead_zero.mp h
      have he := (OperandSafety.read_leaf_self (by intro e; simp [Value.childAt]) hr).2
      exact (hn he).elim
  | succ i => exact ⟨⟨i, P⟩, rfl, consAnon_envRead_succ.mp h⟩

private theorem read_pred {Ω : Env} {lv : Literal} {u : Value} {π : Path}
    (h : EnvRead (Env.consAnon (.lit none lv) Ω) π u) (hn : u ≠ .lit none lv) :
    EnvRead Ω (predPath π) u := by
  obtain ⟨ρ, rfl, hr⟩ := read_lit_tail h hn
  exact hr

theorem cons_lit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : LLBC.SimInv D Δ Γ Ω) (lv : Literal) :
    LLBC.SimInv D Δ Γ (Env.consAnon (.lit none lv) Ω) := by
  constructor
  · refine ⟨h.1.declsWf, h.1.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Env.bindings_consAnon, List.mem_cons] at hp
      rcases hp with rfl | hp
      · trivial
      · exact h.1.bindingsWf p hp
    · intro π π' ℓ v v' hr hr' hid hid'
      obtain ⟨ρ, rfl, hs⟩ := read_lit_tail hr (by intro he; subst v; simp [Value.loanId] at hid)
      obtain ⟨ρ', rfl, hs'⟩ := read_lit_tail hr' (by intro he; subst v'; simp [Value.loanId] at hid')
      exact congrArg succPath (h.1.loanUnique hs hs' hid hid')
    · intro π π' ℓ v v' hr hr' hid hid'
      obtain ⟨ρ, rfl, hs⟩ := read_lit_tail hr (by intro he; subst v; simp [Value.mutBorrowId] at hid)
      obtain ⟨ρ', rfl, hs'⟩ := read_lit_tail hr' (by intro he; subst v'; simp [Value.mutBorrowId] at hid')
      exact congrArg succPath (h.1.borrowUnique hs hs' hid hid')
    · intro π vis ℓ α₀ α τ ts hr
      obtain ⟨ρ, he, hs⟩ := read_lit_tail hr (by intro he; cases he)
      obtain ⟨σ, β₀, β, tp₀, tp, vc, hb, ht⟩ := h.1.mlToMb hs
      exact ⟨succPath σ, β₀, β, tp₀, tp, vc,
        hb.imp read_succ (fun ⟨τ_c, h⟩ => ⟨τ_c, read_succ h⟩), ht⟩
    · intro π ℓ α₀ α tp₀ tp vc hr
      obtain ⟨ρ, he, hs⟩ := read_lit_tail hr (by intro he; cases he)
      obtain ⟨σ, vis, β₀, β, τ, ts, hl, ht⟩ := h.1.mbToMl hs
      exact ⟨succPath σ, vis, β₀, β, τ, ts, read_succ hl, ht⟩
    · intro π vis ℓ Α_c α τ ts hr
      obtain ⟨ρ, he, hs⟩ := read_lit_tail hr (by intro he; cases he)
      obtain ⟨σ, β, tp₀, tp, tc₀, tc, vc, hb, ht⟩ := h.1.cmlToCmb hs
      exact ⟨succPath σ, β, tp₀, tp, tc₀, tc, vc, read_succ hb, ht⟩
    · intro π ℓ Α_c β tp₀ tp tc₀ tc vc hr
      obtain ⟨ρ, he, hs⟩ := read_lit_tail hr (by intro he; cases he)
      obtain ⟨σ, vis, α, τ, ts, hl, ht⟩ := h.1.cmbToCml hs
      exact ⟨succPath σ, vis, α, τ, ts, read_succ hl, ht⟩
    · intros; rename_i hl hb
      obtain ⟨ρ_l, he_l, hl₀⟩ := read_lit_tail hl (by intro he; cases he)
      obtain ⟨ρ_b, he_b, hb₀⟩ := read_lit_tail hb (by intro he; cases he)
      exact h.1.rlRbCompat hl₀ hb₀
    · intros; rename_i hl hb
      obtain ⟨ρ_l, he_l, hl₀⟩ := read_lit_tail hl (by intro he; cases he)
      obtain ⟨ρ_b, he_b, hb₀⟩ := read_lit_tail hb (by intro he; cases he)
      exact h.1.crlCrbCompat hl₀ hb₀
  · exact h.2.consAnon Value.ClosedCycles.lit

private theorem read_fnPtr_tail {Ω : Env} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty} {u : Value} {π : Path}
    (h : EnvRead (Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω) π u) (hn : u ≠ .fnPtr f τs τ_fn τ_fn_0) :
    ∃ ρ, π = succPath ρ ∧ EnvRead Ω ρ u := by
  obtain ⟨i, P⟩ := π
  cases i with
  | zero =>
      have hr := consAnon_envRead_zero.mp h
      have he := (OperandSafety.read_leaf_self (by intro e; simp [Value.childAt]) hr).2
      exact (hn he).elim
  | succ i => exact ⟨⟨i, P⟩, rfl, consAnon_envRead_succ.mp h⟩

theorem cons_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : LLBC.SimInv D Δ Γ Ω) (hv : (Value.fnPtr f τs τ_fn τ_fn_0).WeakWellFormed D Δ) :
    LLBC.SimInv D Δ Γ (Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω) := by
  constructor
  · refine ⟨h.1.declsWf, h.1.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Env.bindings_consAnon, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hv
      · exact h.1.bindingsWf p hp
    · intro π π' ℓ v v' hr hr' hid hid'
      obtain ⟨ρ, rfl, hs⟩ := read_fnPtr_tail hr (by intro he; subst v; simp [Value.loanId] at hid)
      obtain ⟨ρ', rfl, hs'⟩ := read_fnPtr_tail hr' (by intro he; subst v'; simp [Value.loanId] at hid')
      exact congrArg succPath (h.1.loanUnique hs hs' hid hid')
    · intro π π' ℓ v v' hr hr' hid hid'
      obtain ⟨ρ, rfl, hs⟩ := read_fnPtr_tail hr (by intro he; subst v; simp [Value.mutBorrowId] at hid)
      obtain ⟨ρ', rfl, hs'⟩ := read_fnPtr_tail hr' (by intro he; subst v'; simp [Value.mutBorrowId] at hid')
      exact congrArg succPath (h.1.borrowUnique hs hs' hid hid')
    · intro π vis ℓ α₀ α τ ts hr
      obtain ⟨ρ, he, hs⟩ := read_fnPtr_tail hr (by intro he; cases he)
      obtain ⟨σ, β₀, β, tp₀, tp, vc, hb, ht⟩ := h.1.mlToMb hs
      exact ⟨succPath σ, β₀, β, tp₀, tp, vc,
        hb.imp read_succ (fun ⟨τ_c, h⟩ => ⟨τ_c, read_succ h⟩), ht⟩
    · intro π ℓ α₀ α tp₀ tp vc hr
      obtain ⟨ρ, he, hs⟩ := read_fnPtr_tail hr (by intro he; cases he)
      obtain ⟨σ, vis, β₀, β, τ, ts, hl, ht⟩ := h.1.mbToMl hs
      exact ⟨succPath σ, vis, β₀, β, τ, ts, read_succ hl, ht⟩
    · intro π vis ℓ Α_c α τ ts hr
      obtain ⟨ρ, he, hs⟩ := read_fnPtr_tail hr (by intro he; cases he)
      obtain ⟨σ, β, tp₀, tp, tc₀, tc, vc, hb, ht⟩ := h.1.cmlToCmb hs
      exact ⟨succPath σ, β, tp₀, tp, tc₀, tc, vc, read_succ hb, ht⟩
    · intro π ℓ Α_c β tp₀ tp tc₀ tc vc hr
      obtain ⟨ρ, he, hs⟩ := read_fnPtr_tail hr (by intro he; cases he)
      obtain ⟨σ, vis, α, τ, ts, hl, ht⟩ := h.1.cmbToCml hs
      exact ⟨succPath σ, vis, α, τ, ts, read_succ hl, ht⟩
    · intros; rename_i hl hb
      obtain ⟨ρ_l, he_l, hl₀⟩ := read_fnPtr_tail hl (by intro he; cases he)
      obtain ⟨ρ_b, he_b, hb₀⟩ := read_fnPtr_tail hb (by intro he; cases he)
      exact h.1.rlRbCompat hl₀ hb₀
    · intros; rename_i hl hb
      obtain ⟨ρ_l, he_l, hl₀⟩ := read_fnPtr_tail hl (by intro he; cases he)
      obtain ⟨ρ_b, he_b, hb₀⟩ := read_fnPtr_tail hb (by intro he; cases he)
      exact h.1.crlCrbCompat hl₀ hb₀
  · refine h.2.consAnon (Value.ClosedCycles.of_children trivial ?_)
    intro e w hch
    cases e with
    | var | deref | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hch

theorem tail_lit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {lv : Literal}
    {q : Option (SymbolicId × Bool)}
    (h : LLBC.SimInv D Δ Γ (Env.consAnon (.lit q lv) Ω)) : LLBC.SimInv D Δ Γ Ω := by
  constructor
  · refine ⟨h.1.declsWf, h.1.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact h.1.bindingsWf p (by simp only [Env.bindings_consAnon, List.mem_cons]; exact Or.inr hp)
    · intro π π' ℓ v v' hr hr' hid hid'
      exact succPath_injective (h.1.loanUnique (read_succ hr) (read_succ hr') hid hid')
    · intro π π' ℓ v v' hr hr' hid hid'
      exact succPath_injective (h.1.borrowUnique (read_succ hr) (read_succ hr') hid hid')
    · intro π vis ℓ α₀ α τ ts hr
      obtain ⟨σ, β₀, β, tp₀, tp, vc, hb, ht⟩ := h.1.mlToMb (read_succ hr)
      rcases hb with hb | ⟨τ_c, hb⟩
      · obtain ⟨σ', he, hb'⟩ := read_lit_tail hb (by intro he; cases he)
        exact ⟨σ', β₀, β, tp₀, tp, vc, Or.inl hb', ht⟩
      · obtain ⟨σ', he, hb'⟩ := read_lit_tail hb (by intro he; cases he)
        exact ⟨σ', β₀, β, tp₀, tp, vc, Or.inr ⟨τ_c, hb'⟩, ht⟩
    · intro π ℓ α₀ α tp₀ tp vc hr
      obtain ⟨σ, vis, β₀, β, τ, ts, hl, ht⟩ := h.1.mbToMl (read_succ hr)
      obtain ⟨σ', he, hl'⟩ := read_lit_tail hl (by intro he; cases he)
      exact ⟨σ', vis, β₀, β, τ, ts, hl', ht⟩
    · intro π vis ℓ Α_c α τ ts hr
      obtain ⟨σ, β, tp₀, tp, tc₀, tc, vc, hb, ht⟩ := h.1.cmlToCmb (read_succ hr)
      obtain ⟨σ', he, hb'⟩ := read_lit_tail hb (by intro he; cases he)
      exact ⟨σ', β, tp₀, tp, tc₀, tc, vc, hb', ht⟩
    · intro π ℓ Α_c β tp₀ tp tc₀ tc vc hr
      obtain ⟨σ, vis, α, τ, ts, hl, ht⟩ := h.1.cmbToCml (read_succ hr)
      obtain ⟨σ', he, hl'⟩ := read_lit_tail hl (by intro he; cases he)
      exact ⟨σ', vis, α, τ, ts, hl', ht⟩
    · intros; rename_i hl hb
      exact h.1.rlRbCompat (read_succ hl) (read_succ hb)
    · intros; rename_i hl hb
      exact h.1.crlCrbCompat (read_succ hl) (read_succ hb)
  · exact h.2.tail_consAnon

/-- Dropping an anonymous function pointer preserves the invariant. -/
theorem tail_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : LLBC.SimInv D Δ Γ (Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω)) : LLBC.SimInv D Δ Γ Ω := by
  constructor
  · refine ⟨h.1.declsWf, h.1.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact h.1.bindingsWf p (by simp only [Env.bindings_consAnon, List.mem_cons]; exact Or.inr hp)
    · intro π π' ℓ v v' hr hr' hid hid'
      exact succPath_injective (h.1.loanUnique (read_succ hr) (read_succ hr') hid hid')
    · intro π π' ℓ v v' hr hr' hid hid'
      exact succPath_injective (h.1.borrowUnique (read_succ hr) (read_succ hr') hid hid')
    · intro π vis ℓ α₀ α τ ts hr
      obtain ⟨σ, β₀, β, tp₀, tp, vc, hb, ht⟩ := h.1.mlToMb (read_succ hr)
      rcases hb with hb | ⟨τ_c, hb⟩
      · obtain ⟨σ', he, hb'⟩ := read_fnPtr_tail hb (by intro he; cases he)
        exact ⟨σ', β₀, β, tp₀, tp, vc, Or.inl hb', ht⟩
      · obtain ⟨σ', he, hb'⟩ := read_fnPtr_tail hb (by intro he; cases he)
        exact ⟨σ', β₀, β, tp₀, tp, vc, Or.inr ⟨τ_c, hb'⟩, ht⟩
    · intro π ℓ α₀ α tp₀ tp vc hr
      obtain ⟨σ, vis, β₀, β, τ, ts, hl, ht⟩ := h.1.mbToMl (read_succ hr)
      obtain ⟨σ', he, hl'⟩ := read_fnPtr_tail hl (by intro he; cases he)
      exact ⟨σ', vis, β₀, β, τ, ts, hl', ht⟩
    · intro π vis ℓ Α_c α τ ts hr
      obtain ⟨σ, β, tp₀, tp, tc₀, tc, vc, hb, ht⟩ := h.1.cmlToCmb (read_succ hr)
      obtain ⟨σ', he, hb'⟩ := read_fnPtr_tail hb (by intro he; cases he)
      exact ⟨σ', β, tp₀, tp, tc₀, tc, vc, hb', ht⟩
    · intro π ℓ Α_c β tp₀ tp tc₀ tc vc hr
      obtain ⟨σ, vis, α, τ, ts, hl, ht⟩ := h.1.cmbToCml (read_succ hr)
      obtain ⟨σ', he, hl'⟩ := read_fnPtr_tail hl (by intro he; cases he)
      exact ⟨σ', vis, α, τ, ts, hl', ht⟩
    · intros; rename_i hl hb
      exact h.1.rlRbCompat (read_succ hl) (read_succ hb)
    · intros; rename_i hl hb
      exact h.1.crlCrbCompat (read_succ hl) (read_succ hb)
  · exact h.2.tail_consAnon

theorem bindings_cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
    (h : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) (hv : v.WeakWellFormed D Δ) :
    ∀ p ∈ (Env.consAnon v Ω).bindings, p.2.WeakWellFormed D Δ := by
  intro p hp
  simp only [Env.bindings_consAnon, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact hv
  · exact h p hp

theorem bindings_head {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
    (h : ∀ p ∈ (Env.consAnon v Ω).bindings, p.2.WeakWellFormed D Δ) :
    v.WeakWellFormed D Δ :=
  h (.anon, v) (by simp)

theorem bindings_tail {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {vs : List Value}
    (h : ∀ p ∈ (Env.consAnonList vs Ω).bindings, p.2.WeakWellFormed D Δ) :
    ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ := by
  intro p hp
  exact h p (mem_consAnonList_of_mem hp)

theorem bindings_held {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {vs : List Value}
    (h : ∀ p ∈ (Env.consAnonList vs.reverse Ω).bindings, p.2.WeakWellFormed D Δ)
    {v : Value} (hv : v ∈ vs) : v.WeakWellFormed D Δ := by
  have hmem : v ∈ vs.reverse := by simpa only [List.mem_reverse] using hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  exact ((consAnonList_envRead_get hi).mpr (.base rfl rfl)).weak_value h

theorem store_bindings {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v old : Value}
    (hs : LLBC.SimInv D Δ Γ (Env.consAnon v Ω)) (hr : EnvRead Ω π old)
    (hc : Compat D v old) (hw : EnvWrite Ω π v Ω') :
    ∀ p ∈ (Ω'.pushAnon old).bindings, p.2.WeakWellFormed D Δ := by
  have htail := bindings_tail (vs := [v]) hs.1.bindingsWf
  have hv := bindings_head hs.1.bindingsWf
  have hold := hr.weak_value htail
  exact bindings_cons (hw.weak_bindings hs.1.declsWf hs.1.tyVarsWf htail hv hr hc.symm) hold

end WeakOperands

private theorem operand_sequence_preserves {S : Env → Prop}
    {ops : List BC.Operand} {vs : List Value}
    {Ωs : List Env} (henvs : Ωs.length = ops.length + 1)
    (hvalues : vs.length = ops.length)
    (hc : S Ωs[0])
    (hstep : ∀ i (hi : i < ops.length),
      S (Env.consAnonList (vs.take i).reverse Ωs[i]) →
      S (Env.consAnon vs[i] (Env.consAnonList (vs.take i).reverse Ωs[i + 1]))) :
    S (Env.consAnonList vs.reverse Ωs[ops.length]) := by
  have loop : ∀ i (hi : i ≤ ops.length),
      S (Env.consAnonList (vs.take i).reverse Ωs[i]) := by
    intro i
    induction i with
    | zero =>
        intro hi
        simpa only [List.take_zero, List.reverse_nil, Env.consAnonList] using hc
    | succ i ih =>
        intro hi
        have hcur := hstep i (by omega) (ih (by omega))
        have ht : (vs.take (i + 1)).reverse = vs[i] :: (vs.take i).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp
        simpa only [ht, Env.consAnonList] using hcur
  simpa only [← hvalues, List.take_length] using loop ops.length le_rfl

/-- The field premises of `Op-Cons`, read on the instantiated field types
    `T_d.fieldTypes n T_d.emptyLftArgs τargs`. -/
theorem EvalOp.consFields_legacy {D : BC.DeclCtx} {Δ : TyVarCtx} {T_d : BC.TypeDecl} {n : Nat}
    {τargs : List BC.Ty} {υs : List Value} {σ : BC.Subst}
    (hargs : ∀ j (hj : j < τargs.length), BC.Ty.WellFormed D Δ.toBC τargs[j])
    (hσ : σ = T_d.substParams T_d.emptyLftArgs τargs)
    (hlenf : υs.length = (T_d.ctor n).fields.length)
    (hf : ∀ k (hk : k < υs.length),
      CompatType D υs[k] (BC.Ty.subst σ (T_d.ctor n).fields[k])) :
    (∀ τ ∈ τargs, BC.Ty.WellFormed D Δ.toBC τ) ∧
      ∃ τf, T_d.fieldTypes n T_d.emptyLftArgs τargs = τf ∧
        ∃ hlen : υs.length = τf.length, ∀ k (hk : k < υs.length), CompatType D υs[k] τf[k] := by
  subst hσ
  refine ⟨fun τ hτ => ?_, _, rfl, by rw [BC.TypeDecl.length_fieldTypes]; exact hlenf,
    fun k hk => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact hargs j hj
  · rw [BC.TypeDecl.getElem_fieldTypes]
    exact hf k hk

theorem EvalOp.closed_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value}
    (h : EvalOp D Δ Γ Ω op v Ω') (hc : Ω.ClosedCycles) :
    (Env.consAnon v Ω').ClosedCycles := by
  induction h with
  | move hop hp hm hcompat hw =>
      exact hc.move_operand hp hw
  | copy hop hp hcopy henv =>
      subst henv
      exact Env.ClosedCycles.consAnon hc hcopy.closedCycles
  | lit hop hv henv | literalValue hop hv henv =>
      subst hv; subst henv
      exact Env.ClosedCycles.consAnon hc Value.ClosedCycles.lit
  | @tuple Ω op v Ω' ops vs Ωs hop hv henvs hstart hend hvalues hsteps ih =>
      subst hv
      have hstack : (Env.consAnonList vs.reverse Ωs[ops.length]).ClosedCycles :=
        operand_sequence_preserves henvs hvalues (hstart ▸ hc) ih
      rw [hend] at hstack
      have hvs : ∀ v ∈ vs, v.ClosedCycles := by
        intro v hv
        exact hstack.mem_consAnonList (by simpa only [List.mem_reverse] using hv)
      exact Env.ClosedCycles.consAnon hstack.tail_consAnonList
        (Value.ClosedCycles.tuple (fun i hi => hvs _ (List.getElem_mem hi)))
  | @cons Ω op v Ω' T n τs ops vs Ωs Td σ
      hop hv henvs hstart' hd hn hτ hargs' hσ hlenf hf' hvalues hsteps hend ih =>
      obtain ⟨hargs, τf, heq, hlen, hf⟩ := EvalOp.consFields_legacy hargs' hσ hlenf hf'
      have hstart := hstart'.symm
      subst hv
      have hstack : (Env.consAnonList vs.reverse Ωs[ops.length]).ClosedCycles :=
        operand_sequence_preserves henvs hvalues (hstart ▸ hc) ih
      rw [hend] at hstack
      have hvs : ∀ v ∈ vs, v.ClosedCycles := by
        intro v hv
        exact hstack.mem_consAnonList (by simpa only [List.mem_reverse] using hv)
      exact Env.ClosedCycles.consAnon hstack.tail_consAnonList
        (Value.ClosedCycles.adt (fun i hi => hvs _ (List.getElem_mem hi)))

private theorem weak_cons {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {Td : BC.TypeDecl} {αs : List (Option Lifetime)}
    {ts fs : List BC.Ty} {vs : List Value}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T Td) (hn : n < Td.constructors.length)
    (ha : Td.lifetimes.length = αs.length) (ht : Td.typeVars.length = ts.length)
    (hargs : ∀ t ∈ ts, t.WellFormed D Δ.toBC)
    (he : Td.fieldTypes n αs ts = fs) (hlen : vs.length = fs.length)
    (hf : ∀ i (hi : i < vs.length) (hif : i < fs.length), CompatType D vs[i] fs[i])
    (hvs : Values.WeakWellFormed D Δ vs) :
    (Value.adt T n true none ts vs [] none false).WeakWellFormed D Δ := by
  have hargsR : ∀ t ∈ ts, t.WellFormedL D Δ.toBC := fun t ht => (hargs t ht).toL
  have hh : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedL D Δ.toBC :=
    BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨Td, hd, by simpa using ha, ht⟩, hargsR⟩
  have hh' : (BC.Ty.adt T ((List.replicate Td.lifetimes.length none).map BC.LftVar.ofOpt)
      ts).WellFormedL D Δ.toBC :=
    BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨Td, hd, by simp, ht⟩, hargsR⟩
  have hcl : ∀ t ∈ ts, t.Closed := fun t h => (hargs t h).closed
  refine ⟨⟨Td, hd, by simp, by simp, ht.symm, hn, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩, hvs, hargs⟩
  dsimp only
  intro fs' he'
  simp only [Option.map_none, Option.getD_none] at he'
  have hlenf : fs.length = fs'.length := by
    rw [← he, ← he']
    simp only [BC.TypeDecl.fieldTypes, List.length_map]
  refine ⟨hlen.trans hlenf, ?_⟩
  intro i hi hi'
  have hif : i < fs.length := by omega
  have hc := BC.TypeDecl.fieldTypes_compatRec (n := n) hD hd hh hh' rfl hcl hcl i
    (by simpa only [he] using hif) (by simpa only [he'] using hi')
  exact (hf i hi hif).trans (by simpa only [he, he'] using hc)

theorem EvalOp.weak_bindings_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value}
    (h : EvalOp D Δ Γ Ω op v Ω') (hD : D.WellFormed)
    (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hb : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) :
    ∀ p ∈ (Env.consAnon v Ω').bindings, p.2.WeakWellFormed D Δ := by
  induction h with
  | @move Ω op v Ω' p π τBot hop hp hm hcompat hw =>
      have hold := hp.read_at_output.weak_value hb
      have hbot : (Value.bot none τBot).WeakWellFormed D Δ :=
        hcompat.wf_fwd hD hold.toBCWF
      have hcomp : BC.Compat D v.toBC (Value.bot none τBot).toBC := by
        simp only [Value.toBC]
        exact hcompat.trans (BC.Compat.bot rfl (.refl)).symm
      exact WeakOperands.bindings_cons (hw.weak_bindings hD hΔ hb hbot hp.read_at_output hcomp) hold
  | copy hop hp hc he =>
      subst he
      exact WeakOperands.bindings_cons hb (hc.weak_preserves_value hD (hp.read_at_output.weak_value hb)).1
  | lit hop hv he | literalValue hop hv he =>
      subst hv; subst he
      exact WeakOperands.bindings_cons hb trivial
  | @tuple Ω op v Ω' ops vs Ωs hop hv henvs hstart hend hvalues hsteps ih =>
      subst hv
      have h₀ : ∀ p ∈ Ωs[0].bindings, p.2.WeakWellFormed D Δ := hstart ▸ hb
      have hstack := operand_sequence_preserves
        (S := fun Ω => ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) henvs hvalues h₀ ih
      rw [hend] at hstack
      exact WeakOperands.bindings_cons (WeakOperands.bindings_tail hstack)
        (Values.WeakWellFormed.of_mem (fun v hv => WeakOperands.bindings_held hstack hv))
  | @cons Ω op v Ω' T n τs ops vs Ωs Td σ
      hop hv henvs hstart' hd hn hτ hargs' hσ hlenf hf' hvalues hsteps hend ih =>
      obtain ⟨hargs, τf, heq, hlen, hf⟩ := EvalOp.consFields_legacy hargs' hσ hlenf hf'
      have hstart := hstart'.symm
      subst hv
      have h₀ : ∀ p ∈ Ωs[0].bindings, p.2.WeakWellFormed D Δ := hstart ▸ hb
      have hstack := operand_sequence_preserves
        (S := fun Ω => ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) henvs hvalues h₀ ih
      rw [hend] at hstack
      apply WeakOperands.bindings_cons (WeakOperands.bindings_tail hstack)
      exact weak_cons hD hd hn (by simp [BC.TypeDecl.emptyLftArgs]) hτ hargs heq hlen (fun i hi hi' => hf i hi)
        (Values.WeakWellFormed.of_mem (fun v hv => WeakOperands.bindings_held hstack hv))

theorem EvalOp.weak_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value}
    (h : EvalOp D Δ Γ Ω op v Ω') (hs : LLBC.SimInv D Δ Γ Ω) :
    LLBC.SimInv D Δ Γ (Env.consAnon v Ω') ∧
      (∀ lv, v = .lit none lv → LLBC.SimInv D Δ Γ Ω') := by
  suffices hh : LLBC.SimInv D Δ Γ (Env.consAnon v Ω') from
    ⟨hh, fun lv he => WeakOperands.tail_lit (he ▸ hh)⟩
  refine ⟨?_, h.closed_preserves hs.2⟩
  induction h with
  | move hop hp hm hc hw =>
      exact (EnvWrite.weak_move hs hp hc hw).1
  | copy hop hp hc hΩ =>
      subst hΩ
      exact hs.1.copy hp.read_at_output hc
  | lit hop hv hΩ | literalValue hop hv hΩ =>
      subst hv; subst hΩ
      exact (WeakOperands.cons_lit hs _).1
  | @tuple Ω op v Ω' ops vs Ωs hop hv henvs hstart hend hvalues hsteps ih =>
      subst hv
      have h₀ : LLBC.SimInv D Δ Γ Ωs[0] := hstart ▸ hs
      have hstack : LLBC.SimInv D Δ Γ (Env.consAnonList vs.reverse Ωs[ops.length]) :=
        operand_sequence_preserves henvs hvalues h₀
          (fun i hi hcur => ⟨ih i hi hcur, (hsteps i hi).closed_preserves hcur.2⟩)
      rw [hend] at hstack
      have hagg : (Value.tuple vs).WeakWellFormed D Δ :=
        Values.WeakWellFormed.of_mem (fun v hv => hstack.1.held hv)
      apply hstack.1.pack hagg rfl rfl
        (hfields := fun i hi => .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
        (hback := fun hr hn => envRead_tuple_to_stack' hr hn)
  | @cons Ω op v Ω' T n τs ops vs Ωs Td σ
      hop hv henvs hstart' hd hn hτ hargs' hσ hlenf hf' hvalues hsteps hend ih =>
      obtain ⟨hargs, τf, heq, hlen, hf⟩ := EvalOp.consFields_legacy hargs' hσ hlenf hf'
      have hstart := hstart'.symm
      subst hv
      have h₀ : LLBC.SimInv D Δ Γ Ωs[0] := hstart ▸ hs
      have hstack : LLBC.SimInv D Δ Γ (Env.consAnonList vs.reverse Ωs[ops.length]) :=
        operand_sequence_preserves henvs hvalues h₀
          (fun i hi hcur => ⟨ih i hi hcur, (hsteps i hi).closed_preserves hcur.2⟩)
      rw [hend] at hstack
      have hagg : (Value.adt T n true none τs vs [] none false).WeakWellFormed D Δ :=
        weak_cons hs.1.declsWf hd hn (by simp [BC.TypeDecl.emptyLftArgs]) hτ hargs heq hlen (fun i hi hi' => hf i hi)
          (Values.WeakWellFormed.of_mem (fun v hv => hstack.1.held hv))
      apply hstack.1.pack hagg rfl rfl
        (hfields := fun i hi => .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
        (hback := fun hr hn => envRead_cons_to_stack' hr hn)

/-- The existing layout/runtime certificate is transported using the actual
    weak execution state, without strengthening the certificate itself. -/
theorem OperandPreservation.evalOp_preserves {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {op : BC.Operand} {v : Value}
    (he : EvalOp D Δ Γ Ω op v Ω')
    (hΔc : Δ.TypesClosed) :
    OperandPreservation.Context D Δ Γ Ω → LLBC.SimInv D Δ Γ Ω →
      OperandPreservation.Context D Δ Γ (Env.consAnon v Ω') := by
  induction he with
  | move hop hp hm hc hw =>
      intro h hs
      have hτ := hc.wf_fwd hs.1.declsWf (hs.1.read hp.read_at_output).toBCWF
      exact h.move hp hc hτ hw
  | copy hop hp hc hΩ =>
      intro h hs
      subst hΩ
      exact h.copy hp.read_at_output hc (hs.1.read hp.read_at_output)
  | lit hop hv hΩ | literalValue hop hv hΩ =>
      intro h hs
      subst hv; subst hΩ
      exact h.lit _
  | @tuple Ω op v Ω' ops vs Ωs hop hv henvs hstart hend hvalues hsteps ih =>
      intro h hs
      subst hv
      have h₀ : OperandPreservation.Context D Δ Γ Ωs[0] ∧ LLBC.SimInv D Δ Γ Ωs[0] :=
        ⟨hstart ▸ h, hstart ▸ hs⟩
      have hstack := operand_sequence_preserves
        (S := fun Ω => OperandPreservation.Context D Δ Γ Ω ∧ LLBC.SimInv D Δ Γ Ω)
        henvs hvalues h₀
        (fun i hi hcur => ⟨ih i hi hcur.1 hcur.2,
          ((hsteps i hi).weak_preserves hcur.2).1⟩)
      rw [hend] at hstack
      exact hstack.1.tuple
  | @cons Ω op v Ω' T n τs ops vs Ωs T_d σ
      hop hv henvs hstart' hd hn hτ hargs' hσ hlenf hf' hvalues hsteps hend ih =>
      intro h hs
      obtain ⟨hargs, τf, heq, hlen, hfields⟩ := EvalOp.consFields_legacy hargs' hσ hlenf hf'
      have hstart := hstart'.symm
      subst hv; subst τf
      have h₀ : OperandPreservation.Context D Δ Γ Ωs[0] ∧ LLBC.SimInv D Δ Γ Ωs[0] :=
        ⟨hstart ▸ h, hstart ▸ hs⟩
      have hstack := operand_sequence_preserves
        (S := fun Ω => OperandPreservation.Context D Δ Γ Ω ∧ LLBC.SimInv D Δ Γ Ω)
        henvs hvalues h₀
        (fun i hi hcur => ⟨ih i hi hcur.1 hcur.2,
          ((hsteps i hi).weak_preserves hcur.2).1⟩)
      rw [hend] at hstack
      exact hstack.1.cons (αs := T_d.emptyLftArgs) hd hn (by simp [BC.TypeDecl.emptyLftArgs])
        hτ hargs hlen hfields

end BorrowCheck.LLBCA

end
