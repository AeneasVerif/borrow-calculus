/- `hidden_wf` and `hidden_constraints_valid` when a value without hidden
   lifetimes is pushed as an anonymous binding. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Typing.SharedHiddenConstraints

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem hiddenAdt_foldl_union (s : Finset Lifetime) (l : List (Binder × Value)) :
    l.foldl (fun acc bv => acc ∪ bv.2.hiddenAdt) s =
      s ∪ l.foldl (fun acc bv => acc ∪ bv.2.hiddenAdt) ∅ := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
      simp only [List.foldl_cons]
      rw [ih, ih (∅ ∪ b.2.hiddenAdt), Finset.empty_union, Finset.union_assoc]

theorem Env.hiddenAdt_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).hiddenAdt = v.hiddenAdt ∪ Ω.hiddenAdt := by
  simp only [Env.hiddenAdt, Env.bindings_consAnon, List.foldl_cons]
  rw [hiddenAdt_foldl_union, Finset.empty_union]

private theorem hiddenOf_foldl_add (s : Multiset Lifetime) (l : List (Binder × Value)) :
    l.foldl (fun acc bv => acc + bv.2.hiddenOf) s =
      s + l.foldl (fun acc bv => acc + bv.2.hiddenOf) 0 := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
      simp only [List.foldl_cons]
      rw [ih, ih (0 + b.2.hiddenOf), zero_add, add_assoc]

theorem Env.hiddenOf_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).hiddenOf = v.hiddenOf + Ω.hiddenOf := by
  simp only [Env.hiddenOf, Env.bindings_consAnon, List.foldl_cons]
  rw [hiddenOf_foldl_add, zero_add]

/-- `hidden(Ω)` as a set, after pushing an anonymous value. -/
theorem Env.hiddenOf_toFinset_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).hiddenOf.toFinset = v.hiddenOf.toFinset ∪ Ω.hiddenOf.toFinset := by
  rw [Env.hiddenOf_consAnon, Multiset.toFinset_add]

/-- The hidden constraints stay justified in an environment holding the shared loans and the
    jump targets of `Ω` (with their contents). -/
theorem HiddenConstraintsValid.of_reads {Γ : LftCtx} {Ω Ω' : Env}
    (hsl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {v_l : Value},
      EnvRead Ω π (.shrLoan vis ℓ ρ v_l) → ∃ π', EnvRead Ω' π' (.shrLoan vis ℓ ρ v_l))
    (hj : Env.JumpsIn Ω Ω') (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' := by
  intro c hc
  obtain ⟨π_l, vis, ℓ, ρ, v_l, w, hr, hle, hadt, hlog⟩ := h c hc
  obtain ⟨π', hr'⟩ := hsl hr
  exact ⟨π', vis, ℓ, ρ, v_l, w, hr', hle, hadt, hlog.of_jumpsIn hj⟩

/-- The hidden constraints stay justified in an environment holding every value of `Ω`. -/
theorem HiddenConstraintsValid.of_allReads {Γ : LftCtx} {Ω Ω' : Env}
    (hall : ∀ {π : Path} {w : Value}, EnvRead Ω π w → ∃ π', EnvRead Ω' π' w)
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' :=
  h.of_reads (fun hr => hall hr) ⟨fun hr => hall hr, fun hr => hall hr⟩

/-- Pushing an anonymous value keeps every hidden constraint justified: the
    justifying shared loan and jump targets are still read, one position further. -/
theorem HiddenConstraintsValid.consAnon {Γ : LftCtx} {Ω : Env} (v : Value)
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ (Env.consAnon v Ω) :=
  h.of_allReads (fun {π _} hr => ⟨⟨π.pos + 1, π.projs⟩, consAnon_envRead_succ.mpr hr⟩)

/-- The reserved borrows of `Env.consAnon v Ω` are those of `v` and of `Ω`. -/
theorem Env.HiddenRBs.consAnon {Γ : LftCtx} {Ω : Env} {v : Value} (hv : v.HiddenRBs Γ)
    (h : Env.HiddenRBs Γ Ω) : Env.HiddenRBs Γ (Env.consAnon v Ω) := by
  intro π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  obtain ⟨pos, P⟩ := π
  cases pos with
  | zero => exact hv P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (consAnon_envRead_zero.mp hr)
  | succ i => exact h _ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (consAnon_envRead_succ.mp hr)

theorem Env.HiddenRBs.head {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.HiddenRBs Γ (Env.consAnon v Ω)) : v.HiddenRBs Γ :=
  fun P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr =>
    h ⟨0, P⟩ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (consAnon_envRead_zero.mpr hr)

theorem Env.HiddenRBs.of_consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.HiddenRBs Γ (Env.consAnon v Ω)) : Env.HiddenRBs Γ Ω :=
  fun π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr =>
    h ⟨π.pos + 1, π.projs⟩ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (consAnon_envRead_succ.mpr hr)

/-- A value without child which is not a view holder only reads itself. -/
theorem Value.noViewHolder_of_leaf {v : Value} (hleaf : ∀ e, v.childAt e = none)
    (hv : ¬ v.ViewHolder) : ∀ P w, Read v P w → ¬ w.ViewHolder := by
  intro P w hr
  cases P with
  | nil =>
      obtain rfl := hr.det (.base rfl rfl)
      exact hv
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

/-- After writing over `old` a value whose reserved borrows are within `old`, every view holder
    is one of the source environment, one of the written value, or the shell of one of the
    source environment. -/
theorem EnvWrite.shell_cases {Ω Ω' : Env} {π : Path} {w old : Value}
    (ho : EnvRead Ω π old) (hwold : w.RBsWithin old)
    (hw : EnvWrite Ω π w Ω') {σ : Path} {x : Value} (hr : EnvRead Ω' σ x)
    (hx : x.ViewHolder) :
    (∃ S, Read w S x) ∨ (∃ σ' x₀, EnvRead Ω σ' x₀ ∧ x₀.ShellOf x) := by
  rcases hw.read_cases hr with ⟨-, hr₀⟩ | ⟨S, -, hrS⟩ | ⟨S, hq, hS, old', hro, hwo⟩
  · exact Or.inr ⟨σ, x, hr₀, .same rfl⟩
  · exact Or.inl ⟨S, hrS⟩
  · refine Or.inr ⟨σ, old', hro, hwo.shellOf ?_ hwold hS hx⟩
    obtain ⟨pos, P⟩ := σ
    subst hq
    obtain ⟨mid, hmid, hrest⟩ := EnvRead.split ho
    obtain rfl := EnvRead.det hro hmid
    exact hrest

/-- After writing a value without reserved borrow, every view holder is the shell of a view
    holder of the environment holding the written value as an extra anonymous binding. -/
theorem EnvWrite.shells {Ω Ω' : Env} {π : Path} {w old : Value} (ho : EnvRead Ω π old)
    (hwrb : ∀ P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
      ¬ Read w P (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f))
    (hw : EnvWrite Ω π w Ω') {σ : Path} {x : Value} (hr : EnvRead Ω' σ x)
    (hx : x.ViewHolder) : ∃ σ' x₀, EnvRead (Env.consAnon w Ω) σ' x₀ ∧ x₀.ShellOf x := by
  rcases hw.shell_cases ho (.of_noRB hwrb) hr hx with ⟨S, hrS⟩ | ⟨σ', x₀, hr₀, hs⟩
  · exact ⟨⟨0, S⟩, x, consAnon_envRead_zero.mpr hrS, .same rfl⟩
  · exact ⟨⟨σ'.pos + 1, σ'.projs⟩, x₀, consAnon_envRead_succ.mpr hr₀, hs⟩

/-- `hidden_wf` transfers to a weaker lifetime context with the same hidden lifetimes and
    more live lifetimes. -/
theorem HiddenWf.mono {D : BC.DeclCtx} {Γ Γ' : LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le Γ Γ') (hhidden : Γ'.hidden = Γ.hidden)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (h : HiddenWf D Γ Ω) : HiddenWf D Γ' Ω := by
  obtain ⟨h₁, ⟨h₂, h₃, h₄⟩, h₅, h₆, h₇⟩ := h
  have hliveBC : Γ.toBC.live ⊆ Γ'.toBC.live := by
    intro γ hγ
    simp only [LftCtx.toBC, Finset.mem_sdiff] at hγ ⊢
    exact ⟨hlive γ hγ.1, hhidden ▸ hγ.2⟩
  refine ⟨h₁, ⟨h₂, h₃, hhidden ▸ h₄⟩, fun x w hm => hhidden ▸ h₅ x w hm,
    fun π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr => ?_,
    Env.HiddenFutureViews.mono (Γ := Γ) (fun hl => hle.lftLe hl) (fun hd => hle.lftDead hd)
      hhidden.subset hliveBC h₇⟩
  exact HiddenRBOk.mono (Γ := Γ) (fun hl => hle.lftLe hl) (fun hl => hle.lftLe hl)
    hhidden.subset hliveBC (fun hd => hle.lftDead hd) (h₆ π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr)

/-- A value without reserved borrow satisfies the reserved-borrow conjunct. -/
theorem Value.HiddenRBs.of_not_read {Γ : LftCtx} {v : Value}
    (h : ∀ P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
      ¬ Read v P (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f)) : v.HiddenRBs Γ :=
  fun P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr => (h P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr).elim

/-- Pushing an anonymous value that contains no ADT value and whose hidden lifetimes are
    hidden keeps `hidden_wf`, given the future-view conjunct of the result. -/
theorem HiddenWf.consAnon_fv {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {v : Value}
    (hadt : ∀ P T n cons αs? τs vs ηs, ¬ Read v P (.adt T n cons αs? τs vs ηs))
    (hhid : v.hiddenOf.toFinset ⊆ Γ.hidden) (hrb : v.HiddenRBs Γ)
    (hfv' : Env.HiddenFutureViews Γ (Env.consAnon v Ω))
    (h : HiddenWf D Γ Ω) : HiddenWf D Γ (Env.consAnon v Ω) := by
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed, hrbs, -⟩ := h
  have back : ∀ {π : Path} {T n cons αs? τs vs ηs},
      EnvRead (Env.consAnon v Ω) π (.adt T n cons αs? τs vs ηs) →
        ∃ i, π.pos = i + 1 ∧ EnvRead Ω ⟨i, π.projs⟩ (.adt T n cons αs? τs vs ηs) := by
    intro π T n cons αs? τs vs ηs hr
    obtain ⟨pos, P⟩ := π
    cases pos with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) (hadt _ _ _ _ _ _ _ _)
    | succ i => exact ⟨i, rfl, consAnon_envRead_succ.mp hr⟩
  refine ⟨fun π T n cons αs? τs vs ηs hr => ?_, ⟨fun π T n cons αs? τs vs ηs hr => ?_,
    fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_, ?_,
    hfv'⟩
  · obtain ⟨i, -, hr⟩ := back hr
    exact hdecl _ T n cons αs? τs vs ηs hr
  · obtain ⟨i, -, hr⟩ := back hr
    exact hnodup _ T n cons αs? τs vs ηs hr
  · obtain ⟨i, hi, hr⟩ := back hr
    obtain ⟨j, hj, hr'⟩ := back hr'
    refine hdisj _ _ T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' ?_
    intro he
    apply hne
    obtain ⟨pos, P⟩ := π
    obtain ⟨pos', P'⟩ := π'
    simp only [Path.mk.injEq] at he hi hj ⊢
    exact ⟨by omega, he.2⟩
  · rw [Env.hiddenOf_toFinset_consAnon]
    exact Finset.union_subset hhid hsub
  · intro x w hm
    rw [Env.bindings_consAnon, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
    · exact hnamed x w hm
  · intro π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
    obtain ⟨pos, P⟩ := π
    cases pos with
    | zero => exact hrb P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (consAnon_envRead_zero.mp hr)
    | succ i => exact hrbs _ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (consAnon_envRead_succ.mp hr)

/-- Pushing an anonymous value that contains no ADT value, whose hidden lifetimes are hidden
    and which holds no view holder keeps `hidden_wf`. -/
theorem HiddenWf.consAnon {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {v : Value}
    (hadt : ∀ P T n cons αs? τs vs ηs, ¬ Read v P (.adt T n cons αs? τs vs ηs))
    (hhid : v.hiddenOf.toFinset ⊆ Γ.hidden) (hrb : v.HiddenRBs Γ)
    (hnh : ∀ P w, Read v P w → ¬ w.ViewHolder)
    (h : HiddenWf D Γ Ω) : HiddenWf D Γ (Env.consAnon v Ω) :=
  h.consAnon_fv hadt hhid hrb
    (Env.HiddenFutureViews.of_reads (h := h.futureViews) fun {π w} hr hw => by
      obtain ⟨pos, P⟩ := π
      cases pos with
      | zero => exact absurd hw (hnh _ _ (consAnon_envRead_zero.mp hr))
      | succ i => exact ⟨_, consAnon_envRead_succ.mp hr⟩)

/-- Popping an anonymous value keeps `hidden_wf`. -/
theorem HiddenWf.of_consAnon {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : HiddenWf D Γ (Env.consAnon v Ω)) : HiddenWf D Γ Ω := by
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed, hrbs, hfv⟩ := h
  refine ⟨fun π T n cons αs? τs vs ηs hr => ?_, ⟨fun π T n cons αs? τs vs ηs hr => ?_,
    fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_, ?_,
    Env.HiddenFutureViews.of_reads (h := hfv) fun {π _} hr _ => ⟨⟨π.pos + 1, π.projs⟩, consAnon_envRead_succ.mpr hr⟩⟩
  · obtain ⟨i, P⟩ := π
    exact hdecl _ T n cons αs? τs vs ηs (consAnon_envRead_succ.mpr hr)
  · obtain ⟨i, P⟩ := π
    exact hnodup _ T n cons αs? τs vs ηs (consAnon_envRead_succ.mpr hr)
  · obtain ⟨i, P⟩ := π
    obtain ⟨j, P'⟩ := π'
    refine hdisj _ _ T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs'
      (consAnon_envRead_succ.mpr hr) (consAnon_envRead_succ.mpr hr') ?_
    intro he
    apply hne
    simp only [Path.mk.injEq, Nat.add_right_cancel_iff] at he ⊢
    exact he
  · rw [Env.hiddenOf_toFinset_consAnon] at hsub
    exact Finset.union_subset_right hsub
  · intro x w hm
    apply hnamed x w
    rw [Env.bindings_consAnon]
    exact List.mem_cons_of_mem _ hm
  · intro π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
    obtain ⟨i, P⟩ := π
    exact hrbs _ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (consAnon_envRead_succ.mpr hr)

/-- Popping an anonymous value containing no shared loan and no jump target keeps every
    hidden constraint justified. -/
theorem HiddenConstraintsValid.of_consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (hno : ∀ P vis ℓ ρ w, ¬ Read v P (.shrLoan vis ℓ ρ w))
    (hnb : ∀ P ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w,
      ¬ Read v P (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w))
    (hnr : ∀ P vis ℓ Α β₀ β τ_f τs w, ¬ Read v P (.cyclicResLoan vis ℓ Α β₀ β τ_f τs w))
    (h : HiddenConstraintsValid Γ (Env.consAnon v Ω)) : HiddenConstraintsValid Γ Ω := by
  refine h.of_reads ?_ ⟨?_, ?_⟩
  · intro π vis ℓ ρ v_l hr
    obtain ⟨i, P_l⟩ := π
    cases i with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) (hno _ _ _ _ _)
    | succ i => exact ⟨⟨i, P_l⟩, consAnon_envRead_succ.mp hr⟩
  · intro π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w hr
    obtain ⟨i, P_l⟩ := π
    cases i with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) (hnb _ _ _ _ _ _ _ _ _)
    | succ i => exact ⟨⟨i, P_l⟩, consAnon_envRead_succ.mp hr⟩
  · intro π vis ℓ Α β₀ β τ_f τs w hr
    obtain ⟨i, P_l⟩ := π
    cases i with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) (hnr _ _ _ _ _ _ _ _ _)
    | succ i => exact ⟨⟨i, P_l⟩, consAnon_envRead_succ.mp hr⟩

/-- A literal only reads itself. -/
theorem Read.lit_eq {q : Option (SymbolId × Bool)} {lv : Literal} {P : PathElems}
    {w : Value} (h : Read (.lit q lv) P w) : w = .lit q lv := by
  cases h with
  | base _ he => exact he
  | var he0 _ _ => simp at he0
  | derefBox he0 _ _ => simp at he0
  | derefMutBorrow he0 _ _ => simp at he0
  | cyclicMutBorrow he0 _ _ => simp at he0
  | virtualMutLoan he0 _ _ => simp at he0
  | fakeMutLoan he0 _ _ => simp at he0
  | bot he0 _ _ => simp at he0
  | shrLoan he0 _ _ => simp at he0
  | fieldTuple he0 _ _ _ => simp at he0
  | fieldAdt he0 _ _ _ => simp at he0
  | resLoan he0 | activatedResLoan he0 | ghost he0 | activatedResBorrow he0 | cyclicResLoan he0 => cases he0
  | ifThenElse he0 => cases he0

/-- A literal contains no ADT value. -/
theorem Read.lit_not_adt {q : Option (SymbolId × Bool)} {lv : Literal} :
    ∀ P T n cons αs? τs vs ηs, ¬ Read (.lit q lv) P (.adt T n cons αs? τs vs ηs) := by
  intro P T n cons αs? τs vs ηs h
  cases h with
  | base _ he => cases he
  | var he0 _ _ => simp at he0
  | derefBox he0 _ _ => simp at he0
  | derefMutBorrow he0 _ _ => simp at he0
  | cyclicMutBorrow he0 _ _ => simp at he0
  | virtualMutLoan he0 _ _ => simp at he0
  | fakeMutLoan he0 _ _ => simp at he0
  | bot he0 _ _ => simp at he0
  | shrLoan he0 _ _ => simp at he0
  | fieldTuple he0 _ _ _ => simp at he0
  | fieldAdt he0 _ _ _ => simp at he0
  | resLoan he0 | activatedResLoan he0 | ghost he0 | activatedResBorrow he0 | cyclicResLoan he0 => cases he0
  | ifThenElse he0 => cases he0

/-- A value of a pushed anonymous binding that contains no cyclic value: every cyclic value of
    `Env.consAnon v Ω` is read in `Ω`, one position further. -/
private theorem consAnon_read_cyclic {Ω : Env} {v : Value}
    (hnc : ∀ P r, Read v P r → ¬ r.IsCyclic) {π : Path} {w : Value} (hw : w.IsCyclic)
    (hr : EnvRead (Env.consAnon v Ω) π w) :
    ∃ i, π = ⟨i + 1, π.projs⟩ ∧ EnvRead Ω ⟨i, π.projs⟩ w := by
  obtain ⟨pos, P⟩ := π
  cases pos with
  | zero => exact absurd hw (hnc P w (consAnon_envRead_zero.mp hr))
  | succ i => exact ⟨i, rfl, consAnon_envRead_succ.mp hr⟩

/-- Pushing an anonymous value that contains no cyclic value keeps `cyclic_sets_covered`:
    the pairs and their anchor walks are those of `Ω`, one position further. -/
theorem CyclicSetsCovered.consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (hnc : ∀ P r, Read v P r → ¬ r.IsCyclic)
    (h : CyclicSetsCovered Γ Ω) : CyclicSetsCovered Γ (Env.consAnon v Ω) :=
  h.relocate (fun π => ⟨π.pos + 1, π.projs⟩) (fun _ _ => rfl)
    (fun hr => consAnon_envRead_succ.mpr hr)
    (fun hw hr => by
      obtain ⟨i, hπ, hr'⟩ := consAnon_read_cyclic hnc hw hr
      exact ⟨⟨i, _⟩, hr', hπ.symm⟩)

/-- A walk of `Env.consAnon v Ω` started in the pushed value `v`, which contains no cyclic
    value, never leaves it. -/
private theorem OuterSharedLoans.pos_zero_of_consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (hnc : ∀ P r, Read v P r → ¬ r.IsCyclic)
    {Α Α' : BC.LftSet} {π π' : Path} {w : Value} {P : Projs}
    (h : OuterSharedLoans Γ (Env.consAnon v Ω) Α π w P Α' π') :
    π.pos = 0 → EnvRead (Env.consAnon v Ω) π w → π'.pos = 0 := by
  have hzero : ∀ {π : Path} {w : Value}, π.pos = 0 → EnvRead (Env.consAnon v Ω) π w →
      Read v π.projs w := by
    intro π w hp hr
    obtain ⟨pos, P⟩ := π
    subst hp
    exact consAnon_envRead_zero.mp hr
  induction h with
  | base _ =>
      intro hp _
      exact hp
  | ifThenElse hv _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.ifThenElse rfl rfl (Read.base rfl rfl)))
  | derefBox hv _ _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.derefBox rfl rfl (Read.base rfl rfl)))
  | derefMutBorrow hv _ _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
  | enterSharedLoan hv _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  | enterVirtualMutLoan hv _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
  | enterFakeMutLoan hv _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
  | cyclicMutLoan hv _ _ _ =>
      intro hp hread
      subst hv
      exact absurd trivial (hnc _ _ (hzero hp hread))
  | cyclicResBorrow hv _ _ _ _ =>
      intro hp hread
      subst hv
      exact absurd trivial (hnc _ _ (hzero hp hread))
  | enterVirtualBottom hv _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.bot rfl rfl (Read.base rfl rfl)))
  | enterActivatedResBorrow hv _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.activatedResBorrow rfl rfl (Read.base rfl rfl)))
  | enterResLoan hv _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.resLoan rfl rfl (Read.base rfl rfl)))
  | enterActivatedResLoan hv _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.activatedResLoan rfl rfl (Read.base rfl rfl)))
  | enterGhost hv _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.ghost rfl rfl (Read.base rfl rfl)))
  | fieldTuple hv hi _ _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.fieldTuple rfl hi rfl (Read.base rfl rfl)))
  | fieldAdt hv hf _ _ ih =>
      intro hp hread
      subst hv
      exact ih hp (EnvRead.snoc hread (Read.fieldAdt rfl hf rfl (Read.base rfl rfl)))

/-- Popping an anonymous value that contains no cyclic value keeps `cyclic_sets_covered`: an
    anchor walk starting in it never reaches a cyclic loan or borrow of `Ω`, so it starts in
    `Ω`. -/
theorem CyclicSetsCovered.of_consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (hnc : ∀ P r, Read v P r → ¬ r.IsCyclic)
    (h : CyclicSetsCovered Γ (Env.consAnon v Ω)) : CyclicSetsCovered Γ Ω := by
  let f : Path → Path := fun π => ⟨π.pos - 1, π.projs⟩
  have hf : ∀ (π : Path) (Q : PathElems), f (π ++ Q) = f π ++ Q := fun _ _ => rfl
  have hfw : ∀ {π : Path} {w : Value}, EnvRead Ω π w →
      EnvRead (Env.consAnon v Ω) ⟨π.pos + 1, π.projs⟩ w :=
    fun hr => consAnon_envRead_succ.mpr hr
  have hcyc : ∀ {π : Path} {w : Value}, w.IsCyclic → EnvRead (Env.consAnon v Ω) π w →
      EnvRead Ω (f π) w := by
    intro π w hw hr
    obtain ⟨i, hπ, hr'⟩ := consAnon_read_cyclic hnc hw hr
    rw [hπ]
    exact hr'
  have hsrc : ∀ {π_src : Path} {v_src : Value} {Α_l : BC.LftSet} {P_src : Projs} {π_l : Path},
      EnvRead (Env.consAnon v Ω) π_src v_src →
      OuterSharedLoans Γ (Env.consAnon v Ω) ∅ π_src v_src P_src Α_l ⟨π_l.pos + 1, π_l.projs⟩ →
      EnvRead Ω (f π_src) v_src ∧ OuterSharedLoans Γ Ω ∅ (f π_src) v_src P_src Α_l π_l := by
    intro π_src v_src Α_l P_src π_l hr hw
    obtain ⟨pos, Q⟩ := π_src
    cases pos with
    | zero => exact absurd (hw.pos_zero_of_consAnon hnc rfl hr) (Nat.succ_ne_zero _)
    | succ i => exact ⟨consAnon_envRead_succ.mp hr, hw.relocate f hf hcyc⟩
  constructor
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl
    obtain ⟨π_src, v_src, P_src, Α_l, hr, hw, hcov⟩ :=
      h.1 _ ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c _ vis α τ_f τs (hfw hb) (hfw hl)
    obtain ⟨hr', hw'⟩ := hsrc hr hw
    exact ⟨f π_src, v_src, P_src, Α_l, hr', hw', hcov⟩
  · intro π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb
    obtain ⟨π_src, v_src, P_src, Α_b, hr, hw, hcov⟩ :=
      h.2 _ vis ℓ Α_c β₀ β τ_f τs v_c _ β_b τ_b_0 τ_b τ_p τs' (hfw hl) (hfw hb)
    obtain ⟨hr', hw'⟩ := hsrc hr hw
    exact ⟨f π_src, v_src, P_src, Α_b, hr', hw', hcov⟩

private theorem envRead_head_iff {b : Binder} {v : Value} {es : List EnvElem}
    {π : Path} {w : Value} :
    EnvRead ⟨.binding b v :: es⟩ π w ↔ EnvRead (Env.consAnon v ⟨es⟩) π w := by
  have hl : ∀ i, (Env.mk (.binding b v :: es)).lookup i = (Env.consAnon v ⟨es⟩).lookup i := by
    intro i
    simp only [Env.lookup, Env.bindings, Env.consAnon, List.filterMap_cons]
    cases i with
    | zero => rfl
    | succ i => rfl
  constructor
  · intro h
    cases h with
    | base hlook hr => exact .base ((hl _).symm ▸ hlook) hr
  · intro h
    cases h with
    | base hlook hr => exact .base ((hl _) ▸ hlook) hr

/-- Replacing a head binding without cyclic value by another one (any binder) keeps
    `cyclic_sets_covered`: no pair lives in it and no anchor walk reaching a pair starts
    in it. -/
theorem CyclicSetsCovered.replace_head {Γ : LftCtx} {b b' : Binder} {v v' : Value}
    {es : List EnvElem}
    (hnc : ∀ P r, Read v P r → ¬ r.IsCyclic) (hnc' : ∀ P r, Read v' P r → ¬ r.IsCyclic)
    (h : CyclicSetsCovered Γ ⟨.binding b v :: es⟩) :
    CyclicSetsCovered Γ ⟨.binding b' v' :: es⟩ :=
  ((CyclicSetsCovered.of_consAnon hnc
    (h.of_envRead_iff (fun {_ _} => envRead_head_iff.symm))).consAnon hnc').of_envRead_iff
    (fun {_ _} => envRead_head_iff)

private theorem bindings_head {b : Binder} {v : Value} {es : List EnvElem} :
    (Env.mk (.binding b v :: es)).bindings = (b, v) :: (Env.mk es).bindings := by
  simp only [Env.bindings, List.filterMap_cons]

private theorem hiddenOf_head {b b' : Binder} {v : Value} {es : List EnvElem} :
    (Env.mk (.binding b v :: es)).hiddenOf = (Env.mk (.binding b' v :: es)).hiddenOf := by
  simp only [Env.hiddenOf, bindings_head, List.foldl_cons]

/-- Changing the binder of the head binding keeps `hidden_wf` when a new name binds a value
    whose BC view does not mention hidden lifetimes. -/
private theorem HiddenWf.swap_binder {D : BC.DeclCtx} {Γ : LftCtx} {b b' : Binder}
    {v : Value} {es : List EnvElem}
    (hn : ∀ x, b' = .named x → b = .named x ∨ v.toBC.lifetimes ∩ Γ.hidden = ∅)
    (h : HiddenWf D Γ ⟨.binding b v :: es⟩) : HiddenWf D Γ ⟨.binding b' v :: es⟩ := by
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed, hrbs, hfv⟩ := h
  have hr : ∀ {π : Path} {w : Value},
      EnvRead ⟨.binding b' v :: es⟩ π w → EnvRead ⟨.binding b v :: es⟩ π w :=
    fun hw => envRead_head_iff.mpr (envRead_head_iff.mp hw)
  refine ⟨fun π T n cons αs? τs vs ηs hw => hdecl π T n cons αs? τs vs ηs (hr hw),
    ⟨fun π T n cons αs? τs vs ηs hw => hnodup π T n cons αs? τs vs ηs (hr hw),
    fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hw hw' hne =>
      hdisj π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' (hr hw) (hr hw') hne,
    hiddenOf_head ▸ hsub⟩, ?_, fun π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hw =>
      hrbs π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f (hr hw),
    Env.HiddenFutureViews.of_reads (h := hfv) fun {π _} hw _ => ⟨π, hr hw⟩⟩
  intro x w hm
  rw [bindings_head, List.mem_cons] at hm
  rcases hm with hm | hm
  · obtain ⟨hb, rfl⟩ := Prod.mk.inj hm
    rcases hn x hb.symm with hb' | hl
    · exact hnamed x w (by rw [bindings_head, hb']; exact List.mem_cons_self)
    · exact hl
  · exact hnamed x w (by rw [bindings_head]; exact List.mem_cons_of_mem _ hm)

/-- Replacing a head binding by one (any binder) holding a value without ADT value, hidden
    lifetime or hidden lifetime in its BC view keeps `hidden_wf`. -/
theorem HiddenWf.replace_head {D : BC.DeclCtx} {Γ : LftCtx} {b b' : Binder} {v v' : Value}
    {es : List EnvElem}
    (hadt : ∀ P T n cons αs? τs vs ηs, ¬ Read v' P (.adt T n cons αs? τs vs ηs))
    (hhid : v'.hiddenOf = 0) (hbc : v'.toBC.lifetimes ∩ Γ.hidden = ∅) (hrb : v'.HiddenRBs Γ)
    (hnh : ∀ P w, Read v' P w → ¬ w.ViewHolder)
    (h : HiddenWf D Γ ⟨.binding b v :: es⟩) : HiddenWf D Γ ⟨.binding b' v' :: es⟩ :=
  HiddenWf.swap_binder (b := .anon) (fun _ _ => Or.inr hbc)
    ((HiddenWf.of_consAnon (v := v) (HiddenWf.swap_binder (b' := .anon)
      (fun _ he => by cases he) h)).consAnon (Ω := ⟨es⟩) hadt (by rw [hhid]; simp) hrb hnh)

/-- Replacing a head binding holding no shared loan by any binding keeps every hidden
    constraint justified. -/
theorem HiddenConstraintsValid.replace_head {Γ : LftCtx} {b b' : Binder} {v v' : Value}
    {es : List EnvElem} (hno : ∀ P vis ℓ ρ w, ¬ Read v P (.shrLoan vis ℓ ρ w))
    (hnb : ∀ P ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w,
      ¬ Read v P (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w))
    (hnr : ∀ P vis ℓ Α β₀ β τ_f τs w, ¬ Read v P (.cyclicResLoan vis ℓ Α β₀ β τ_f τs w))
    (h : HiddenConstraintsValid Γ ⟨.binding b v :: es⟩) :
    HiddenConstraintsValid Γ ⟨.binding b' v' :: es⟩ := by
  have h₁ : HiddenConstraintsValid Γ (Env.consAnon v ⟨es⟩) :=
    h.of_allReads (fun {π _} hr => ⟨π, envRead_head_iff.mp hr⟩)
  have h₂ := (HiddenConstraintsValid.of_consAnon hno hnb hnr h₁).consAnon v'
  exact h₂.of_allReads (fun {π _} hr => ⟨π, envRead_head_iff.mpr hr⟩)

/-- Boxing the head anonymous value keeps `cyclic_sets_covered`: its pairs and anchor walks
    move one `deref` deeper. -/
theorem CyclicSetsCovered.consAnon_box {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : CyclicSetsCovered Γ (Env.consAnon v Ω)) :
    CyclicSetsCovered Γ (Env.consAnon (.box v) Ω) := by
  let f : Path → Path := fun π =>
    match π.pos with
    | 0 => ⟨0, .deref :: π.projs⟩
    | i + 1 => ⟨i + 1, π.projs⟩
  refine h.relocate f ?_ ?_ ?_
  · intro π Q
    obtain ⟨pos, P⟩ := π
    cases pos with
    | zero => rfl
    | succ i => rfl
  · intro π w hr
    obtain ⟨pos, P⟩ := π
    cases pos with
    | zero =>
        exact consAnon_envRead_zero.mpr (Read.derefBox rfl rfl (consAnon_envRead_zero.mp hr))
    | succ i => exact consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)
  · intro π w hw hr
    obtain ⟨pos, P⟩ := π
    cases pos with
    | zero =>
        cases consAnon_envRead_zero.mp hr with
        | base _ he =>
            subst he
            exact hw.elim
        | derefBox hv hP hi =>
            cases hv
            subst hP
            exact ⟨⟨0, _⟩, consAnon_envRead_zero.mpr hi, rfl⟩
        | _ => simp only [reduceCtorEq] at *
    | succ i => exact ⟨⟨i + 1, P⟩, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr), rfl⟩

/-- Every read of `Env.consAnon (.box v) Ω` at a value other than the boxed head itself is a
    read of `Env.consAnon v Ω`, one `deref` shallower in the head binding. -/
private theorem consAnon_box_read_back {Ω : Env} {v w : Value} {π : Path}
    (hne : w ≠ .box v) (hr : EnvRead (Env.consAnon (.box v) Ω) π w) :
    ∃ π₀ : Path, EnvRead (Env.consAnon v Ω) π₀ w ∧
      π = (match π₀.pos with
        | 0 => ⟨0, .deref :: π₀.projs⟩
        | i + 1 => ⟨i + 1, π₀.projs⟩) := by
  obtain ⟨pos, P⟩ := π
  cases pos with
  | zero =>
      cases consAnon_envRead_zero.mp hr with
      | base _ he =>
          subst he
          exact (hne rfl).elim
      | derefBox hv hP hi =>
          cases hv
          subst hP
          exact ⟨⟨0, _⟩, consAnon_envRead_zero.mpr hi, rfl⟩
      | _ => simp only [reduceCtorEq] at *
  | succ i => exact ⟨⟨i + 1, P⟩, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr), rfl⟩

/-- Boxing the head anonymous value keeps `hidden_wf`: its ADT values move one `deref`
    deeper, with the same hidden lists. -/
theorem HiddenWf.consAnon_box {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : HiddenWf D Γ (Env.consAnon v Ω)) : HiddenWf D Γ (Env.consAnon (.box v) Ω) := by
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed, hrbs, hfv⟩ := h
  have back : ∀ {π : Path} {T n cons αs? τs vs ηs},
      EnvRead (Env.consAnon (.box v) Ω) π (.adt T n cons αs? τs vs ηs) →
        ∃ π₀ : Path, EnvRead (Env.consAnon v Ω) π₀ (.adt T n cons αs? τs vs ηs) ∧
          π = (match π₀.pos with
            | 0 => ⟨0, .deref :: π₀.projs⟩
            | i + 1 => ⟨i + 1, π₀.projs⟩) :=
    fun hr => consAnon_box_read_back (by simp) hr
  refine ⟨fun π T n cons αs? τs vs ηs hr => ?_, ⟨fun π T n cons αs? τs vs ηs hr => ?_,
    fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_, ?_,
    Env.HiddenFutureViews.of_reads (h := hfv) fun {π w} hr hw => ?_⟩
  rotate_right
  · obtain ⟨π₀, hr₀, -⟩ := consAnon_box_read_back (by rintro rfl; exact hw) hr
    exact ⟨π₀, hr₀⟩
  · obtain ⟨π₀, hr₀, -⟩ := back hr
    exact hdecl π₀ T n cons αs? τs vs ηs hr₀
  · obtain ⟨π₀, hr₀, -⟩ := back hr
    exact hnodup π₀ T n cons αs? τs vs ηs hr₀
  · obtain ⟨π₀, hr₀, rfl⟩ := back hr
    obtain ⟨π₀', hr₀', rfl⟩ := back hr'
    refine hdisj π₀ π₀' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr₀ hr₀' ?_
    rintro rfl
    exact hne rfl
  · rw [Env.hiddenOf_consAnon] at hsub ⊢
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hsub
  · intro x w hm
    rw [Env.bindings_consAnon, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
    · exact hnamed x w (by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hm)
  · intro π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
    obtain ⟨π₀, hr₀, -⟩ := consAnon_box_read_back (by simp) hr
    exact hrbs π₀ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr₀

/-- Boxing the head anonymous value keeps every hidden constraint justified: a justifying
    shared loan read in the head is read one `deref` deeper. -/
theorem HiddenConstraintsValid.consAnon_box {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : HiddenConstraintsValid Γ (Env.consAnon v Ω)) :
    HiddenConstraintsValid Γ (Env.consAnon (.box v) Ω) := by
  refine h.of_allReads (fun {π w} hr => ?_)
  obtain ⟨pos, P_l⟩ := π
  cases pos with
  | zero =>
      exact ⟨⟨0, .deref :: P_l⟩,
        consAnon_envRead_zero.mpr (Read.derefBox rfl rfl (consAnon_envRead_zero.mp hr))⟩
  | succ i => exact ⟨⟨i + 1, P_l⟩, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)⟩

/-- A literal contains no cyclic value. -/
theorem Read.lit_not_cyclic {q : Option (SymbolId × Bool)} {lv : Literal} :
    ∀ P r, Read (.lit q lv) P r → ¬ r.IsCyclic := by
  intro P r hr hc
  rw [Read.lit_eq hr] at hc
  exact hc

/-- Dropping a head anonymous binding keeps `shc_closed`: every shared borrow and shared loan
    of `Ω` is one of `Env.consAnon v Ω`, one position further. -/
theorem ShcClosed.of_consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : ShcClosed Γ (Env.consAnon v Ω)) : ShcClosed Γ Ω :=
  h.of_read_imp (fun {π _} hr => ⟨⟨π.pos + 1, π.projs⟩, consAnon_envRead_succ.mpr hr⟩)

/-- Pushing an anonymous value that contains no shared borrow and no shared loan keeps
    `shc_closed`: the shared borrows and loans are those of `Ω`, one position further. -/
theorem ShcClosed.consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (hb : ∀ P ℓ α₀ τ₀ α τ, ¬ Read v P (.shrBorrow ℓ α₀ τ₀ α τ))
    (hl : ∀ P vis ℓ ρ v_l, ¬ Read v P (.shrLoan vis ℓ ρ v_l))
    (h : ShcClosed Γ Ω) : ShcClosed Γ (Env.consAnon v Ω) := by
  apply h.of_shared_read_imp
  · intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨pos, P⟩ := π
    cases pos with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) (hb _ _ _ _ _ _)
    | succ i => exact ⟨⟨i, P⟩, consAnon_envRead_succ.mp hr⟩
  · intro π vis ℓ ρ v_l hr
    obtain ⟨pos, P⟩ := π
    cases pos with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) (hl _ _ _ _ _)
    | succ i => exact ⟨⟨i, P⟩, consAnon_envRead_succ.mp hr⟩

/-- Pushing a literal keeps `shc_closed`. -/
theorem ShcClosed.consAnon_lit {Γ : LftCtx} {Ω : Env} {q : Option (SymbolId × Bool)}
    {lv : Literal} (h : ShcClosed Γ Ω) : ShcClosed Γ (Env.consAnon (.lit q lv) Ω) :=
  h.consAnon (fun _ _ _ _ _ _ hr => by cases Read.lit_eq hr)
    (fun _ _ _ _ _ hr => by cases Read.lit_eq hr)

/-- Replacing a head binding by one (any binder) whose value contains no shared borrow and no
    shared loan keeps `shc_closed`. -/
theorem ShcClosed.replace_head {Γ : LftCtx} {b b' : Binder} {v v' : Value}
    {es : List EnvElem}
    (hb : ∀ P ℓ α₀ τ₀ α τ, ¬ Read v' P (.shrBorrow ℓ α₀ τ₀ α τ))
    (hl : ∀ P vis ℓ ρ v_l, ¬ Read v' P (.shrLoan vis ℓ ρ v_l))
    (h : ShcClosed Γ ⟨.binding b v :: es⟩) : ShcClosed Γ ⟨.binding b' v' :: es⟩ :=
  ((ShcClosed.of_consAnon (h.of_read_imp (fun hr => ⟨_, envRead_head_iff.mpr hr⟩))).consAnon
    hb hl).of_read_imp (fun hr => ⟨_, envRead_head_iff.mp hr⟩)

/-- Boxing the head anonymous value keeps `shc_closed`: its shared borrows and loans move one
    `deref` deeper. -/
theorem ShcClosed.consAnon_box {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : ShcClosed Γ (Env.consAnon v Ω)) : ShcClosed Γ (Env.consAnon (.box v) Ω) := by
  apply h.of_shared_read_imp
  · intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨π₀, hr₀, -⟩ := consAnon_box_read_back (fun he => by cases he) hr
    exact ⟨π₀, hr₀⟩
  · intro π vis ℓ ρ v_l hr
    obtain ⟨π₀, hr₀, -⟩ := consAnon_box_read_back (fun he => by cases he) hr
    exact ⟨π₀, hr₀⟩

end BorrowCheck.LLBCA

end
