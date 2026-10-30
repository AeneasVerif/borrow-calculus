/-
  Checked environment refinement preserves the simulation invariant.
  Checked environment refinement is a Lean-only proof device (`Proofs/CheckedRefinement.lean`).
-/
module

public import BorrowCheck.LLBCA.Proofs.CheckedRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve
public import BorrowCheck.LLBCA.Proofs.Typing.ShcRev
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.HiddenRefine

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Refine.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h : Refine D Δ Γ Ω Ω₁) (h' : Refine D Δ Γ Ω₁ Ω₂) :
    Refine D Δ Γ Ω Ω₂ := by
  induction h with
  | refl heq =>
      subst_vars
      exact h'
  | step hstep htail ih => exact .step hstep (ih h')

open BorrowCheck.BC (LftCtx)

/-- A root write is precisely the corresponding binding update. -/
theorem EnvWrite.root_eq {Ω Ω' : Env} {i : Nat} {v v' : Value}
    (hlook : Ω.lookup i = some v) (hwrite : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Ω' = Ω.update i v' :=
  hwrite.det (.base hlook (.base rfl rfl) rfl)

/-- A checked root replacement respects the frozen outer frames, whether the
    selected binding lies in the current frame or an outer frame. -/
theorem CheckBinding.outerFramesFrozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (h : CheckBinding D Δ Γ Ω i v') (hlook : Ω.lookup i = some v)
    (hf : Env.OuterFramesFrozen Γ Ω) :
    Env.OuterFramesFrozen Γ (Ω.update i v') := by
  by_cases hi : i < Ω.curFrame.bindings.length
  · exact hf.update_of_lt hi
  · obtain ⟨b, old, hget, hwf, hal, hmb, hsb, hforget, hfrozen, -⟩ := h
    exact hf.update hlook (fun _ => hfrozen (Nat.le_of_not_gt hi))

/-- A checked root replacement supplies local guards for every output binding;
    all outgoing pointers here are still checked against the source. -/
theorem CheckBinding.bindings {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v' : Value}
    (h : CheckBinding D Δ Γ Ω i v')
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hanon : Env.AnonDroppable D Δ Γ Ω) :
    ∀ p ∈ (Ω.update i v').bindings,
      p.2.WellFormed D Δ Γ ∅ false ∧ p.2.AllValidLifetimes Γ ∧
      p.2.MutBorrowLinked D Δ Γ Ω ∧ p.2.SharedBorrowLinked D Δ Γ Ω ∧
      (p.1 = .anon → Forgettable₀ D Δ (.ext Γ) ∅ false p.2) := by
  obtain ⟨b, old, hget, hwf', hal, hmb, hsb, hforget, hfrozen, -⟩ := h
  intro p hp
  rw [Env.bindings_update Ω i v' hget] at hp
  rcases List.mem_or_eq_of_mem_set hp with hp | rfl
  · obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hp
    have hlook : Ω.lookup j = some p.2 := by
      simp only [Env.lookup, List.getElem?_eq_getElem hj, heq, Option.map_some]
    have hr : EnvRead Ω ⟨j, []⟩ p.2 := .base hlook (.base rfl rfl)
    exact ⟨hwf.bindingsWf p hp, hwf.allLive_of_envRead hr,
      hwf.mutBorrowLinked_of_envRead hr, hwf.sharedBorrowLinked_of_envRead hr,
      hanon hp⟩
  · exact ⟨hwf', hal, hmb, hsb, hforget⟩

/-- Every checked ordinary root subtype preserves the complete invariant and
    counted acyclicity. This includes anonymous and outer-frame bindings. -/
theorem DirectRefine.physical_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v)
    (hsub : Subtype D Δ (.ext Γ) ∅ Ω.loanSet v v')
    (hcheck : CheckBinding D Δ Γ Ω i v')
    (hwrite : EnvWrite Ω ⟨i, []⟩ v' Ω')
    (hkeep : Value.CyclicContentsKept D Δ Γ v v') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hf := hcheck.outerFramesFrozen hlook hinv.core.outerFrozen
  obtain ⟨b, old, hget, hwf', hal, hmb, hsb, hforget, hfrozen, hnamed, hret⟩ := hcheck
  have hlookOld : Ω.lookup i = some old := by
    simp only [Env.lookup, hget, Option.map_some]
  have heq : old = v := Option.some.inj (hlookOld.symm.trans hlook)
  subst old
  have hbindings :=
    RetargetedBindings.updateAt hwf hget hforget hsub hal hwf' hmb hsb hkeep
  have hΩ := hwrite.root_eq hlook
  subst Ω'
  have hhw : HiddenWf D Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  exact hbindings.simInvariant_of_permissive_hidden hwf.declsWf hwf.mono_allowDead
    hinv.core.anonDroppable hclosed hinv.borrowDepAcyclic hf
    (by simpa only [Env.consAnonList_nil] using hinv.shcClosed)
    (by simpa only [Env.consAnonList_nil] using hinv.hiddenConstraintsValid)
    hhw.hiddenListsDistinct
    (BindingsHiddenKept.update hhw hget
      (hsub.hiddenOf_hidden_of_retained_hidden hret
        (hhw.hiddenOf_hidden_of_mem (List.mem_of_getElem? hget))) hnamed)

/-- Lift a value-level initial refinement through its actual root write. -/
theorem EnvWrite.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {i : Nat} {v w : Value}
    (hwrite : EnvWrite Ω ⟨i, []⟩ w Ω') (hlook : Ω.lookup i = some v)
    (hrel : InitialViews D Δ Γ v w) : Env.InitialViews D Δ Γ Ω Ω' := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have heq := hwrite.root_eq hlook
  subst Ω'
  exact Env.InitialViews.update hget hrel

/-- Every initial-view generator preserves counted acyclicity. Its local
    checks are needed for typing/linkage preservation, but not for this exact
    runtime-graph transport. -/
theorem DirectRefine.initial_acyclic
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value}
    {α : Option Lifetime}
    (hacyc : Ω.BorrowDepAcyclic) (hlook : Ω.lookup i = some v)
    (hread : Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ) v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') : Ω'.BorrowDepAcyclic :=
  (hroot.initialViews hlook (InitialViews.of_write hread hsub hwrite)).borrowDepAcyclic hacyc

/-- Folds of the recorded constraints agree on pointwise-agreeing lists. -/
private theorem sharedHiddenConstraints_foldl_congr {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {R : Value → Value → Prop} {cs ds : List Value} (h : List.Forall₂ R cs ds)
    (heq : ∀ c d, R c d → d ∈ ds →
      Value.sharedHiddenConstraints Γ m d = Value.sharedHiddenConstraints Γ m c)
    (acc : Finset BC.LftConstraint) :
    ds.foldl (fun acc x => acc ∪ Value.sharedHiddenConstraints Γ m x) acc =
      cs.foldl (fun acc x => acc ∪ Value.sharedHiddenConstraints Γ m x) acc := by
  induction h generalizing acc with
  | nil => rfl
  | @cons c d cs ds hcd _ ih =>
      simp only [List.foldl_cons]
      rw [heq c d hcd (List.mem_cons_self ..)]
      exact ih (fun c' d' h' hd' => heq c' d' h' (List.mem_cons_of_mem _ hd')) _

/-- An initial-view refinement keeps the recorded hidden constraints: it changes only the
    initial views of shared borrows, which record nothing. -/
private theorem InitialViews.sharedHiddenConstraints_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γv Γ : LftCtx} :
    ∀ (m : BC.ExtSubtypeMode) {v w : Value}, InitialViews D Δ Γv v w →
      Value.sharedHiddenConstraints Γ m w = Value.sharedHiddenConstraints Γ m v := by
  have key : ∀ n, ∀ (w : Value), sizeOf w < n → ∀ (m : BC.ExtSubtypeMode) (v : Value),
      InitialViews D Δ Γv v w →
      Value.sharedHiddenConstraints Γ m w = Value.sharedHiddenConstraints Γ m v := by
    intro n
    induction n with
    | zero => intro w hw; omega
    | succ n ih =>
        intro w hw m v h
        cases w with
        | lit | mutLoan | deadMutBorrow | cyclicMutLoan | deadShrBorrow | resBorrow
        | cyclicResBorrow | fnPtr =>
            have hinv : v = _ := h.invert_back
            subst hinv
            rfl
        | bot ov τ =>
            cases ov with
            | none =>
                have hinv : v = _ := h.invert_back
                subst hinv
                rfl
            | some d =>
                obtain ⟨c, rfl, hc⟩ := h.invert_back
                simp only [Value.sharedHiddenConstraints_botSome]
                exact ih d (by simp at hw; omega) m c hc
        | var a d =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, -⟩ := hinv
            simp only [Value.sharedHiddenConstraints_var]
        | shrBorrow ℓ a₀ p α t =>
            have hinv := h.invert_back
            obtain ⟨p₀, rfl, -⟩ := hinv
            simp only [Value.sharedHiddenConstraints_shrBorrow]
        | cyclicMutBorrow ℓ Α_c β p₀ p t₀ t d =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, -⟩ := hinv
            simp only [Value.sharedHiddenConstraints_cyclicMutBorrow]
        | cyclicResLoan vis ℓ Α_c b₀ β f ts d =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, -⟩ := hinv
            simp only [Value.sharedHiddenConstraints_cyclicResLoan]
        | box d =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, hc⟩ := hinv
            simp only [Value.sharedHiddenConstraints_box]
            exact ih d (by simp at hw; omega) m c hc
        | ghost d ηs =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, hc⟩ := hinv
            simp only [Value.sharedHiddenConstraints_ghost]
            exact ih d (by simp at hw; omega) m c hc
        | fakeMutLoan α d =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, hc⟩ := hinv
            simp only [Value.sharedHiddenConstraints_fakeMutLoan]
            exact ih d (by simp at hw; omega) m c hc
        | virtualMutLoan a₀ α d f ts =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, hc⟩ := hinv
            simp only [Value.sharedHiddenConstraints_virtualMutLoan]
            exact ih d (by simp at hw; omega) m c hc
        | shrLoan vis ℓ α d =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, hc⟩ := hinv
            simp only [Value.sharedHiddenConstraints_shrLoan]
            exact ih d (by simp at hw; omega) m c hc
        | ifThenElse sy b d τ_i_0 τ =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, hc⟩ := hinv
            simp only [Value.sharedHiddenConstraints_ifThenElse]
            exact ih d (by simp at hw; omega) m c hc
        | activatedResBorrow α p β f d =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, hc⟩ := hinv
            simp only [Value.sharedHiddenConstraints_activatedResBorrow]
            exact ih d (by simp at hw; omega) m c hc
        | activatedResLoan α p t β f d ηs =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, hc⟩ := hinv
            simp only [Value.sharedHiddenConstraints_activatedResLoan]
            exact ih d (by simp at hw; omega) m c hc
        | mutBorrow ℓ a₀ α p₀ p d =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, hc⟩ := hinv
            simp only [Value.sharedHiddenConstraints_mutBorrow]
            exact ih d (by simp at hw; omega) _ c hc
        | resLoan res ℓ a₀ α p d vis b₀ β f ts =>
            have hinv := h.invert_back
            obtain ⟨c, rfl, hc⟩ := hinv
            simp only [Value.sharedHiddenConstraints_resLoan]
            exact ih d (by simp at hw; omega) _ c hc
        | tuple ds =>
            have hinv := h.invert_back
            obtain ⟨cs, rfl, hcs⟩ := hinv
            have hsize : ∀ d ∈ ds, sizeOf d < n := by
              intro d hd
              have := List.sizeOf_lt_of_mem hd
              simp at hw
              omega
            have hfold := fun (m' : BC.ExtSubtypeMode) =>
              sharedHiddenConstraints_foldl_congr (Γ := Γ) (m := m') hcs.forall₂
                (fun c d hcd hd => ih d (hsize d hd) m' c hcd) ∅
            cases m with
            | sharedStrict => simp [Value.sharedHiddenConstraints]
            | regular =>
                simp only [Value.sharedHiddenConstraints]
                exact hfold _
            | fnptr =>
                simp only [Value.sharedHiddenConstraints]
                exact hfold _
            | sharedExists ρ =>
                simp only [Value.sharedHiddenConstraints]
                exact hfold _
        | adt T k cons αs ts ds ηs =>
            have hinv := h.invert_back
            obtain ⟨cs, rfl, hcs⟩ := hinv
            have hsize : ∀ d ∈ ds, sizeOf d < n := by
              intro d hd
              have := List.sizeOf_lt_of_mem hd
              simp at hw
              omega
            cases m with
            | sharedStrict => simp [Value.sharedHiddenConstraints]
            | regular => simp [Value.sharedHiddenConstraints]
            | fnptr => simp [Value.sharedHiddenConstraints]
            | sharedExists ρ =>
                cases ρ with
                | none => simp [Value.sharedHiddenConstraints]
                | some ρ =>
                    simp only [Value.sharedHiddenConstraints]
                    rw [sharedHiddenConstraints_foldl_congr (Γ := Γ) hcs.forall₂
                      (fun c d hcd hd => ih d (hsize d hd) _ c hcd) ∅]
  intro m v w h
  exact key _ w (Nat.lt_succ_self _) m v h

/-- `shc_closed(Γ, Ω)` transports along a relation of reads which keeps the shared borrows
    (initial lifetime, identifier) and the shared loans with recorded-constraint-equal
    contents. -/
private theorem ShcClosed.of_readBack {Γ : LftCtx} {Ω Ω' : Env} (h : ShcClosed Γ Ω)
    (R : Value → Value → Prop)
    (hback : ∀ {π w}, EnvRead Ω' π w → ∃ v, EnvRead Ω π v ∧ R v w)
    (hsb : ∀ {v ℓ α₀ τ₀ α τ}, R v (.shrBorrow ℓ α₀ τ₀ α τ) →
      ∃ τ₀' α' τ', v = .shrBorrow ℓ α₀ τ₀' α' τ')
    (hsl : ∀ {v vis ℓ ρ v_l}, R v (.shrLoan vis ℓ ρ v_l) →
      ∃ vis' ρ' v_l', v = .shrLoan vis' ℓ ρ' v_l' ∧ ∀ m,
        Value.sharedHiddenConstraints Γ m v_l = Value.sharedHiddenConstraints Γ m v_l') :
    ShcClosed Γ Ω' := by
  intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hα hl c hc
  obtain ⟨vb, hvb, hrb⟩ := hback hb
  obtain ⟨τ₀', α', τ', rfl⟩ := hsb hrb
  obtain ⟨vl, hvl, hrl⟩ := hback hl
  obtain ⟨vis', ρ', v_l', rfl, heq⟩ := hsl hrl
  exact h π_b ℓ α₀ τ₀' α' τ' π_l vis' ρ' v_l' hvb hα hvl c (by rw [← heq]; exact hc)

private theorem ShcClosed.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γv Γ : LftCtx}
    {Ω Ω' : Env} (henv : Env.InitialViews D Δ Γv Ω Ω') (h : ShcClosed Γ Ω) :
    ShcClosed Γ Ω' := by
  apply h.of_readBack (InitialViews D Δ Γv) henv.read_back
  · intro v ℓ α₀ τ₀ α τ hr
    obtain ⟨p₀, rfl, -⟩ := hr.invert_back
    exact ⟨p₀, α, τ, rfl⟩
  · intro v vis ℓ ρ v_l hr
    obtain ⟨c, rfl, hc⟩ := hr.invert_back
    exact ⟨vis, ρ, c, rfl, fun m => InitialViews.sharedHiddenConstraints_eq m hc⟩

/-- A current-view refinement keeps the recorded hidden constraints: it changes only the
    current views of shared borrows and the content of dead fake mutable loans' views, keeping
    every ADT header and hidden list. -/
private theorem CurrentViews.sharedHiddenConstraints_eq {D : BC.DeclCtx} {Γs : BC.LftCtx}
    {Γ : LftCtx} :
    ∀ (m : BC.ExtSubtypeMode) {v w : Value}, CurrentViews D Γs v w →
      Value.sharedHiddenConstraints Γ m w = Value.sharedHiddenConstraints Γ m v := by
  have key : ∀ n, ∀ (w : Value), sizeOf w < n → ∀ (m : BC.ExtSubtypeMode) (v : Value),
      CurrentViews D Γs v w →
      Value.sharedHiddenConstraints Γ m w = Value.sharedHiddenConstraints Γ m v := by
    intro n
    induction n with
    | zero => intro w hw; omega
    | succ n ih =>
        intro w hw m v h
        cases w with
        | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | virtualMutLoan | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
        | resLoan | activatedResLoan | cyclicResLoan | bot | fnPtr | ifThenElse | ghost =>
            have hinv : v = _ := h.symm.invert
            subst hinv
            rfl
        | shrBorrow ℓ a₀ p α t =>
            obtain ⟨σ, rfl, -⟩ := h.symm.invert
            simp only [Value.sharedHiddenConstraints_shrBorrow]
        | box c =>
            obtain ⟨d, rfl, hd⟩ := h.symm.invert
            simp only [Value.sharedHiddenConstraints_box]
            exact ih c (by simp at hw; omega) m d hd.symm
        | fakeMutLoan α c =>
            obtain ⟨d, rfl, hd⟩ := h.symm.invert
            simp only [Value.sharedHiddenConstraints_fakeMutLoan]
            exact ih c (by simp at hw; omega) m d hd.symm
        | shrLoan vis ℓ α c =>
            obtain ⟨d, rfl, hd⟩ := h.symm.invert
            simp only [Value.sharedHiddenConstraints_shrLoan]
            exact ih c (by simp at hw; omega) m d hd.symm
        | mutBorrow ℓ a₀ α p₀ p c =>
            obtain ⟨d, rfl, hd⟩ := h.symm.invert
            simp only [Value.sharedHiddenConstraints_mutBorrow]
            exact ih c (by simp at hw; omega) _ d hd.symm
        | tuple cs =>
            obtain ⟨ds, rfl, hds⟩ := h.symm.invert
            have hsize : ∀ c ∈ cs, sizeOf c < n := by
              intro c hc
              have := List.sizeOf_lt_of_mem hc
              simp at hw
              omega
            have hfold := fun (m' : BC.ExtSubtypeMode) =>
              sharedHiddenConstraints_foldl_congr (Γ := Γ) (m := m') hds.symm.forall₂
                (fun d c hdc hc => ih c (hsize c hc) m' d hdc) ∅
            cases m with
            | sharedStrict => simp [Value.sharedHiddenConstraints]
            | regular =>
                simp only [Value.sharedHiddenConstraints]
                exact hfold _
            | fnptr =>
                simp only [Value.sharedHiddenConstraints]
                exact hfold _
            | sharedExists ρ =>
                simp only [Value.sharedHiddenConstraints]
                exact hfold _
        | adt T k cons αs ts cs ηs =>
            cases cons with
            | false =>
                have hinv : v = _ := h.symm.invert
                subst hinv
                rfl
            | true =>
                obtain ⟨ds, rfl, hds⟩ := h.symm.invert
                have hsize : ∀ c ∈ cs, sizeOf c < n := by
                  intro c hc
                  have := List.sizeOf_lt_of_mem hc
                  simp at hw
                  omega
                cases m with
                | sharedStrict => simp [Value.sharedHiddenConstraints]
                | regular => simp [Value.sharedHiddenConstraints]
                | fnptr => simp [Value.sharedHiddenConstraints]
                | sharedExists ρ =>
                    cases ρ with
                    | none => simp [Value.sharedHiddenConstraints]
                    | some ρ =>
                        simp only [Value.sharedHiddenConstraints]
                        rw [sharedHiddenConstraints_foldl_congr (Γ := Γ) hds.symm.forall₂
                          (fun d c hdc hc => ih c (hsize c hc) _ d hdc) ∅]
  intro m v w h
  exact key _ w (Nat.lt_succ_self _) m v h

private theorem ShcClosed.currentViews {D : BC.DeclCtx} {Γs : BC.LftCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (henv : Env.CurrentViews D Γs Ω Ω') (h : ShcClosed Γ Ω) :
    ShcClosed Γ Ω' := by
  apply h.of_readBack (CurrentViews D Γs) henv.read_back
  · intro v ℓ α₀ τ₀ α τ hr
    obtain ⟨σ, rfl, -⟩ := hr.symm.invert
    exact ⟨τ₀, α, σ, rfl⟩
  · intro v vis ℓ ρ v_l hr
    obtain ⟨d, rfl, hd⟩ := hr.symm.invert
    exact ⟨vis, ρ, d, rfl, fun m => CurrentViews.sharedHiddenConstraints_eq m hd.symm⟩

/-- A cyclic refinement keeps the recorded hidden constraints: it keeps the structure, the ADT
    hidden lists and the initial lifetimes of mutable borrows and reserved loans (it may unfold
    a folded ADT value or make a shared loan invisible, neither of which is recorded). -/
private theorem CyclicRepr.sharedHiddenConstraints_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γs Γ : LftCtx} :
    ∀ (m : BC.ExtSubtypeMode) {v w : Value}, CyclicRepr D Δ Γs v w →
      Value.sharedHiddenConstraints Γ m w = Value.sharedHiddenConstraints Γ m v := by
  have key : ∀ n, ∀ (w : Value), sizeOf w < n → ∀ (m : BC.ExtSubtypeMode) (v : Value),
      CyclicRepr D Δ Γs v w →
      Value.sharedHiddenConstraints Γ m w = Value.sharedHiddenConstraints Γ m v := by
    intro n
    induction n with
    | zero => intro w hw; omega
    | succ n ih =>
        intro w hw m v h
        cases w with
        | lit | deadMutBorrow | deadShrBorrow | fnPtr =>
            have hinv : v = _ := h.invert_back
            subst hinv
            rfl
        | var x d =>
            obtain ⟨c, rfl, -⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_var]
        | shrBorrow ℓ a₀ p α t =>
            obtain ⟨τ', rfl, -⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_shrBorrow]
        | cyclicMutBorrow ℓ Α_c β p₀ p t₀ t d =>
            obtain ⟨c, rfl, -⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_cyclicMutBorrow]
        | cyclicResLoan vis ℓ Α_c b₀ β f ts d =>
            obtain ⟨c, ts₀, rfl, -, -⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_cyclicResLoan]
        | mutLoan vis ℓ a₀ α f σs =>
            obtain ⟨τs, rfl, -⟩ := h.invert_back
            cases m with
            | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]
        | cyclicMutLoan vis ℓ Α_c α f σs =>
            obtain ⟨τ_f, τs, rfl, -⟩ := h.invert_back
            cases m with
            | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]
        | resBorrow res ℓ a₀ α p ts b₀ β f₀ f =>
            obtain ⟨ts₀, rfl, -⟩ := h.invert_back
            cases m with
            | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]
        | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
            obtain ⟨p₀, ts₀, rfl, -⟩ := h.invert_back
            cases m with
            | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]
        | bot d τ =>
            obtain ⟨c, rfl, hc⟩ := h.invert_back
            cases d with
            | none =>
                cases c with
                | none => rfl
                | some c => cases hc
            | some d =>
                cases c with
                | none => cases hc
                | some c =>
                    simp only [Value.sharedHiddenConstraints_botSome]
                    exact ih d (by simp at hw; omega) m c hc
        | box d =>
            obtain ⟨c, rfl, hc⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_box]
            exact ih d (by simp at hw; omega) m c hc
        | ghost d ηs =>
            obtain ⟨c, rfl, hc⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_ghost]
            exact ih d (by simp at hw; omega) m c hc
        | fakeMutLoan α d =>
            obtain ⟨c, rfl, hc⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_fakeMutLoan]
            exact ih d (by simp at hw; omega) m c hc
        | virtualMutLoan a₀ α d f σs =>
            obtain ⟨c, τs, rfl, -, hc⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_virtualMutLoan]
            exact ih d (by simp at hw; omega) m c hc
        | shrLoan vis' ℓ α d =>
            obtain ⟨vis, c, rfl, -, hc⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_shrLoan]
            exact ih d (by simp at hw; omega) m c hc
        | ifThenElse sy b d τ_i_0 τ =>
            obtain ⟨c, τ₀, rfl, -, hc⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_ifThenElse]
            exact ih d (by simp at hw; omega) m c hc
        | activatedResBorrow α p β f d =>
            obtain ⟨c, p₀, rfl, -, hc⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_activatedResBorrow]
            exact ih d (by simp at hw; omega) m c hc
        | activatedResLoan α p t β f d ηs =>
            obtain ⟨c, f₀, rfl, -, hc⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_activatedResLoan]
            exact ih d (by simp at hw; omega) m c hc
        | mutBorrow ℓ a₀ α p₀ p d =>
            obtain ⟨c, rfl, hc⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_mutBorrow]
            exact ih d (by simp at hw; omega) _ c hc
        | resLoan res ℓ a₀ α p d vis b₀ β f ts =>
            obtain ⟨c, ts₀, rfl, -, hc⟩ := h.invert_back
            simp only [Value.sharedHiddenConstraints_resLoan]
            exact ih d (by simp at hw; omega) _ c hc
        | tuple ds =>
            obtain ⟨cs, rfl, hcs⟩ := h.invert_back
            have hsize : ∀ d ∈ ds, sizeOf d < n := by
              intro d hd
              have := List.sizeOf_lt_of_mem hd
              simp at hw
              omega
            have hfold := fun (m' : BC.ExtSubtypeMode) =>
              sharedHiddenConstraints_foldl_congr (Γ := Γ) (m := m') hcs.forall₂
                (fun c d hcd hd => ih d (hsize d hd) m' c hcd) ∅
            cases m with
            | sharedStrict => simp [Value.sharedHiddenConstraints]
            | regular =>
                simp only [Value.sharedHiddenConstraints]
                exact hfold _
            | fnptr =>
                simp only [Value.sharedHiddenConstraints]
                exact hfold _
            | sharedExists ρ =>
                simp only [Value.sharedHiddenConstraints]
                exact hfold _
        | adt T k q' αs ts ds ηs =>
            obtain ⟨q, αs₀, cs, rfl, -, hcs⟩ := h.invert_back
            have hsize : ∀ d ∈ ds, sizeOf d < n := by
              intro d hd
              have := List.sizeOf_lt_of_mem hd
              simp at hw
              omega
            cases m with
            | sharedStrict => simp [Value.sharedHiddenConstraints]
            | regular => simp [Value.sharedHiddenConstraints]
            | fnptr => simp [Value.sharedHiddenConstraints]
            | sharedExists ρ =>
                cases ρ with
                | none => simp [Value.sharedHiddenConstraints]
                | some ρ =>
                    simp only [Value.sharedHiddenConstraints]
                    rw [sharedHiddenConstraints_foldl_congr (Γ := Γ) hcs.forall₂
                      (fun c d hcd hd => ih d (hsize d hd) _ c hcd) ∅]
  intro m v w h
  exact key _ w (Nat.lt_succ_self _) m v h

private theorem ShcClosed.cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γs Γ : LftCtx}
    {Ω Ω' : Env} (henv : Env.CyclicRepr D Δ Γs Ω Ω') (h : ShcClosed Γ Ω) :
    ShcClosed Γ Ω' := by
  apply h.of_readBack (CyclicRepr D Δ Γs) henv.read_back
  · intro v ℓ α₀ τ₀ α τ hr
    obtain ⟨τ', rfl, -⟩ := hr.invert_back
    exact ⟨τ₀, α, τ', rfl⟩
  · intro v vis ℓ ρ v_l hr
    obtain ⟨vis₀, c, rfl, -, hc⟩ := hr.invert_back
    exact ⟨vis₀, ρ, c, rfl, fun m => CyclicRepr.sharedHiddenConstraints_eq m hc⟩

/-- A cyclic refinement keeps the justifications of the hidden constraints: the shared loans,
    the ADT values (with their hidden lists) below them, and the mutable borrows / reserved loans
    on the way keep their identifiers and initial lifetimes, at the same places. -/
private theorem HiddenConstraintsValid.cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γs Γ : LftCtx} {Ω Ω' : Env} (henv : Env.CyclicRepr D Δ Γs Ω Ω')
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' := by
  intro c hc
  obtain ⟨v_l, v, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hroot, hlog⟩ := h c hc
  obtain ⟨w_l, hroot', hrel_l⟩ : ∃ w_l, HiddenRoot Γ Ω' c.shorter w_l ∧
      CyclicRepr D Δ Γs v_l w_l := by
    cases hroot with
    | sharedLoan hr hle =>
        obtain ⟨w, hw, hrel⟩ := henv.read hr
        obtain ⟨vis', w_l, rfl, -, hrel_l⟩ := hrel.invert
        exact ⟨w_l, .sharedLoan hw hle, hrel_l⟩
    | bot hr =>
        obtain ⟨w, hw, hrel⟩ := henv.read hr
        obtain ⟨d, rfl, hd⟩ := hrel.invert
        cases d with
        | none => exact hd.elim
        | some w_l => exact ⟨w_l, .bot hw, hd⟩
    | anon hm =>
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm
        have hrel := henv j
        rw [List.getElem?_eq_getElem hj, hget] at hrel
        cases hy : Ω'.bindings[j]? with
        | none => rw [hy] at hrel; cases hrel
        | some y =>
            rw [hy] at hrel
            obtain ⟨hb, hrel_l⟩ := hrel
            refine ⟨y.2, .anon ?_, hrel_l⟩
            have hm' := List.mem_of_getElem? hy
            rwa [show y = (.anon, y.2) from Prod.ext hb.symm rfl] at hm'
  obtain ⟨x, hx, hRx⟩ := hlog.cyclicRepr henv hrel_l
  obtain ⟨q', αs', ws, rfl, -, -⟩ := hRx.invert
  exact ⟨w_l, _, ⟨T, n, q', αs', τs, ws, ηs, rfl, hη⟩, hroot', hx⟩

/-- Every checked initial-view refinement preserves the complete simulation
    invariant and counted acyclicity, including opaque and outer-frame writes. -/
theorem DirectRefine.initial_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value}
    {α : Option Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v)
    (hread : Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ) v')
    (hcheck : CheckBinding D Δ Γ Ω i v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have henv := hroot.initialViews hlook (InitialViews.of_write hread hsub hwrite)
  have hΩ := hroot.root_eq hlook
  subst Ω'
  have hf := hcheck.outerFramesFrozen hlook hinv.core.outerFrozen
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hwf' := henv.wellFormed hwf.toWellFormed
    (fun p hp => (hguards p hp).1)
    (fun p hp => (hguards p hp).2.2.1)
    (fun p hp => (hguards p hp).2.2.2.1)
  have hwal : Env.WellFormedAndLive D Δ Γ (Ω.update i v') :=
    ⟨hwf', fun p hp => (hguards p hp).2.1⟩
  refine ⟨⟨?_, ?_, hf⟩, ?_, henv.borrowDepAcyclic hinv.borrowDepAcyclic, ?_, ?_, ?_, ?_⟩
  · simpa only [Env.consAnonList_nil] using hwal
  · intro b w hp hAnon
    exact (hguards (b, w) hp).2.2.2.2 hAnon
  · rw [Env.consAnonList_nil]
    exact henv.closedCycles hclosed
  · have hhwf : HiddenWf D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    simpa only [Env.consAnonList_nil] using hhwf.initialViews henv
  · have hhcv : HiddenConstraintsValid Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenConstraintsValid
    simpa only [Env.consAnonList_nil] using hhcv.initialViews henv
  · have hcsc : CyclicSetsCovered Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.cyclicSetsCovered
    simpa only [Env.consAnonList_nil] using hcsc.initialViews henv
  · have hshc : ShcClosed Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.shcClosed
    simpa only [Env.consAnonList_nil] using hshc.initialViews henv

/-- Lift current-view transport through the actual root update. -/
theorem EnvWrite.currentViews {D : BC.DeclCtx} {Γ_s : LftCtx}
    {Ω Ω' : Env} {i : Nat} {v w : Value}
    (hwrite : EnvWrite Ω ⟨i, []⟩ w Ω') (hlook : Ω.lookup i = some v)
    (hrel : CurrentViews D Γ_s v w) : Env.CurrentViews D Γ_s Ω Ω' := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have heq := hwrite.root_eq hlook
  subst Ω'
  exact Env.CurrentViews.update hget hrel

/-- Every checked current-view generator preserves the full invariant and
    counted acyclicity. The current BC image may genuinely become more precise. -/
theorem DirectRefine.current_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Value}
    {α : Option Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v)
    (hspine : CurrentViewSpine Γ v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ₀ α τ') v')
    (hcheck : CheckBinding D Δ Γ Ω i v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hwfNew : v'.WellFormed D Δ Γ ∅ false := by
    obtain ⟨b, old, hget, hnew⟩ := hcheck
    exact hnew.1
  have hwritten := hwfNew.read_at hwrite.readback hwf.declsWf
  have hc := hsub.toCompatRec hwf.declsWf hwritten.2.2.2.toL
  have henv := hroot.currentViews hlook (CurrentViews.of_write hspine hc hwrite)
  have hΩ := hroot.root_eq hlook
  subst Ω'
  have hf := hcheck.outerFramesFrozen hlook hinv.core.outerFrozen
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hwf' := henv.wellFormed hwf.toWellFormed
    (fun p hp => (hguards p hp).1)
    (fun p hp => (hguards p hp).2.2.1)
    (fun p hp => (hguards p hp).2.2.2.1)
  have hwal : Env.WellFormedAndLive D Δ Γ (Ω.update i v') :=
    ⟨hwf', fun p hp => (hguards p hp).2.1⟩
  refine ⟨⟨?_, ?_, hf⟩, ?_, henv.borrowDepAcyclic hinv.borrowDepAcyclic, ?_, ?_, ?_, ?_⟩
  · simpa only [Env.consAnonList_nil] using hwal
  · intro b w hp hAnon
    exact (hguards (b, w) hp).2.2.2.2 hAnon
  · rw [Env.consAnonList_nil]
    exact henv.closedCycles hclosed
  · have hhw : HiddenWf D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    obtain ⟨⟨b, v₀⟩, hget, hv₀⟩ := Option.map_eq_some_iff.mp hlook
    simp only at hv₀
    subst v₀
    obtain ⟨hM, hof⟩ := hspine.write_hidden hwrite
    rw [Env.consAnonList_nil]
    refine hhw.update_root hget (fun P T n cons αs? τs vs ηs hr =>
      hwfNew.adtShape hwf.declsWf hr) hM ?_ ?_
    · rw [hof]
      intro a ha
      exact hhw.hiddenOf_hidden_of_mem (List.mem_of_getElem? hget) a (Multiset.mem_toFinset.mp ha)
    · intro x hx
      obtain ⟨b', old', hget', -, -, -, -, -, -, hnamed, -⟩ := hcheck
      rw [hget] at hget'
      cases hget'
      exact hnamed x hx
  · have hhcv : HiddenConstraintsValid Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenConstraintsValid
    simpa only [Env.consAnonList_nil] using hhcv.currentViews henv
  · have hcsc : CyclicSetsCovered Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.cyclicSetsCovered
    simpa only [Env.consAnonList_nil] using hcsc.currentViews henv
  · have hshc : ShcClosed Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.shcClosed
    simpa only [Env.consAnonList_nil] using hshc.currentViews henv

/-- Lift structural cyclic representation through its actual root write. -/
theorem EnvWrite.cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {i : Nat} {v w : Value}
    (hwrite : EnvWrite Ω ⟨i, []⟩ w Ω') (hlook : Ω.lookup i = some v)
    (hrel : CyclicRepr D Δ Γ v w) : Env.CyclicRepr D Δ Γ Ω Ω' := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have heq := hwrite.root_eq hlook
  subst Ω'
  exact Env.CyclicRepr.update hget hrel

/-- Preserve the complete invariant for a checked cyclic replacement whose
    actual retained CRL currents are forgettable. -/
theorem DirectRefine.cyclic_preserves_of_currentForget
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v) (hrel : CyclicRepr D Δ Γ v v')
    (hcheck : CheckBinding D Δ Γ Ω i v') (hpairs : CyclicPairs D Δ Γ v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have henv := hroot.cyclicRepr hlook hrel
  have hΩ := hroot.root_eq hlook
  subst Ω'
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have hf := hcheck.outerFramesFrozen hlook hinv.core.outerFrozen
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hpairs' := CyclicPairs.update_bindings hwf.toWellFormed hclosed hget hpairs
  have hwf' := henv.wellFormed_of_currentForget hwf.toWellFormed
    (fun p hp => (hguards p hp).1) hpairs'
  have hwal : Env.WellFormedAndLive D Δ Γ (Ω.update i v') :=
    ⟨hwf', fun p hp => (hguards p hp).2.1⟩
  refine ⟨⟨?_, ?_, hf⟩, ?_, henv.borrowDepAcyclic hinv.borrowDepAcyclic, ?_, ?_, ?_, ?_⟩
  · simpa only [Env.consAnonList_nil] using hwal
  · intro b w hp hAnon
    exact (hguards (b, w) hp).2.2.2.2 hAnon
  · rw [Env.consAnonList_nil]
    exact henv.closedCycles hclosed
  · have hhw : HiddenWf D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    have hwfNew : v'.WellFormed D Δ Γ ∅ false := by
      obtain ⟨b, old, hget, hnew⟩ := hcheck
      exact hnew.1
    rw [Env.consAnonList_nil]
    refine hhw.update_root hget (fun P T n cons αs? τs vs ηs hr =>
      hwfNew.adtShape hwf.declsWf hr) hrel.hiddenAdtM_eq ?_ ?_
    · rw [hrel.hiddenOf_eq]
      intro a ha
      exact hhw.hiddenOf_hidden_of_mem (List.mem_of_getElem? hget) a (Multiset.mem_toFinset.mp ha)
    · intro x hx
      obtain ⟨b', old', hget', -, -, -, -, -, -, hnamed, -⟩ := hcheck
      rw [hget] at hget'
      cases hget'
      exact hnamed x hx
  · have hhcv : HiddenConstraintsValid Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenConstraintsValid
    simpa only [Env.consAnonList_nil] using hhcv.cyclicRepr henv
  · -- TODO(exadt-w3): `cyclic_sets_covered(Γ, Ω.update i v')` preserved by a checked root
    -- refinement (`Env.CyclicRepr`): the cyclic pairs of the refined root are those of `v` at the
    -- same places with the same `Α_c` (cyclic values keep their stored set), but a visible
    -- shared loan on an anchor walk may be hidden, so the walk of the refined environment
    -- loses its lifetime: a member kept or used as a cover through it must be re-covered by
    -- a BC-visible lifetime (`reports/exadt-cyclic-pair.md` §4.2, tracked witnesses).
    sorry
  · have hshc : ShcClosed Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.shcClosed
    simpa only [Env.consAnonList_nil] using hshc.cyclicRepr henv

/-- Every checked cyclic generator preserves the full invariant and counted
    acyclicity. The unrestricted shared-base case uses its general WF theorem. -/
theorem DirectRefine.cyclic_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v) (hrel : CyclicRepr D Δ Γ v v')
    (hcheck : CheckBinding D Δ Γ Ω i v') (hpairs : CyclicPairs D Δ Γ v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  exact DirectRefine.cyclic_preserves_of_currentForget hinv hlook hrel hcheck hpairs hroot

/-- Universal preservation for all four checked generators. -/
theorem DirectRefine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : DirectRefine D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  cases h with
  | physical hlook hs hkeep hc hw =>
      exact DirectRefine.physical_preserves hinv hlook hs hc hw hkeep
  | initial hlook hr hs hcurrent hw hc hroot =>
      exact DirectRefine.initial_preserves hinv hlook hr hs hw hc hroot
  | current hlook hspine hnonempty hinitial hs hw hc hroot =>
      exact DirectRefine.current_preserves hinv hlook hspine hs hw hc hroot
  | cyclic hlook hr hc hp hw =>
      exact DirectRefine.cyclic_preserves hinv hlook hr hc hp hw

/-- Every finite checked refinement chain preserves the unchanged simulation
    invariant and the counted borrow-dependency acyclicity condition. -/
theorem Refine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Refine D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  revert hinv
  induction h with
  | refl heq =>
      intro hinv
      subst_vars
      exact hinv
  | step hstep htail ih =>
      intro hinv
      exact ih (hstep.preserves hinv)

/-- The constructor view `cons(T, c, τ⃗, fields(c, α⃗, τ⃗, []))` of an ADT type
    `T⟨α⃗, τ⃗⟩` mentions only lifetimes of the type (outside the layout annotations). -/
theorem BC.Value.cons_fieldTypes_lifetimes_subset {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} :
    (BC.Value.cons T c τs (T_d.fieldTypes c αs τs [])).lifetimes ⊆
      (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes := by
  intro x h
  simp only [BC.Value.lifetimes] at h
  rcases (BC.Values.mem_foldl_lifetimes_iff.mp h).resolve_left (Finset.notMem_empty x)
    with ⟨υ, hυ, hxυ⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hυ
  rcases BC.TypeDecl.mem_lifetimes_fieldTypes hj hxυ with ha | hg | ⟨v, hv, hxv⟩
  · simp only [BC.Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
      List.mem_map]
    refine Or.inl ⟨_, ⟨some x, ha, rfl⟩, ?_⟩
    simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]
  · simp at hg
  · simp only [BC.Value.lifetimes]
    exact Finset.mem_union_right _
      (BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩))

/-- A selected physical retarget below a named current-frame binding is an
    actual checked refinement step. The existing binding retarget proof
    supplies the root subtype and all source-environment checks. -/
theorem EnvWrite.physicalRefine {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} {x : String}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hfind : Ω.findVarPos x = some π.pos)
    (hread : ∀ root, Ω.lookup π.pos = some root → WriteRead root π.projs old)
    (hsub : Subtype D Δ (.ext Γ) (Ω.alphaAt Γ π) Ω.loanSet old new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hwfNew : new.WellFormed D Δ Γ (Ω.alphaAt Γ π))
    (halNew : new.AllValidLifetimes Γ)
    (hmbNew : new.MutBorrowLinked D Δ Γ Ω)
    (hsbNew : new.SharedBorrowLinked D Δ Γ Ω)
    (hkeepNew : Value.CyclicContentsKept D Δ Γ old new)
    (hleafNew : Value.RetargetLeaf D Δ Γ old new) (hhw : HiddenWf D Γ Ω)
    (hlftNew : new.toBC.lifetimes ⊆ old.toBC.lifetimes)
    (hretNew : ∀ a ∈ new.retained, a ∈ Γ.hidden) :
    Refine D Δ Γ Ω Ω' := by
  have hbindings :=
    hwrite.retargetNamed hwf hfind hread hsub hback hwfNew halNew hmbNew hsbNew hkeepNew
      hleafNew hhw
  cases hwrite with
  | @base root out hlook hw hΩ =>
      subst Ω'
      obtain ⟨⟨b, v⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hlook
      simp only at hv
      subst v
      obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
      have hget' : (Ω.update π.pos out).bindings[π.pos]? = some (b, out) := by
        rw [Env.bindings_update Ω π.pos out hget]
        simp [hi]
      obtain ⟨hi', hvalue'⟩ := List.getElem?_eq_some_iff.mp hget'
      have hroot := hbindings.forall₂.get hi hi'
      change BindingRetargets D Δ Γ Ω Ω.bindings[π.pos]
        (Ω.update π.pos out).bindings[π.pos] at hroot
      rw [hvalue, hvalue'] at hroot
      obtain ⟨hb, hdrop, hs, hal, hwfOut, hml, hmb, hsb⟩ := hroot
      have hnamed := Env.binder_of_findVarPos hfind hget
      have hlt : π.pos < Ω.curFrame.bindings.length := by
        rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
        exact hfind.1
      refine .step (.physical hlook hs
        (Write.cyclicContentsKept_of_writeRead (hread root hlook) hw hkeepNew) ?_
        (.base hlook (.base rfl rfl) rfl)) (.refl rfl)
      /- The hidden facts of the named root `out` (the root with `new` written at `π.projs`)
         follow from those of the root (`hidden_wf`) and of `new`. -/
      have hreadOld : Read root π.projs old := (hread root hlook).toRead
      have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hget
      have hhid : (∀ x, b = .named x → out.toBC.lifetimes ∩ Γ.hidden = ∅) ∧
          out.retained.toFinset ⊆ Γ.hidden := by
        refine ⟨?_, ?_⟩
        · intro x hbx
          subst hbx
          have hroot := hhw.2.2 x root hmem
          refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
          obtain ⟨hyo, hyh⟩ := Finset.mem_inter.mp hy
          have hyr := Write.toBC_lifetimes_subset_union (X := ∅) hw hreadOld
            (fun z hz => Finset.mem_union_left _ (hlftNew hz)) hyo
          rw [Finset.union_empty] at hyr
          have : y ∈ root.toBC.lifetimes ∩ Γ.hidden := Finset.mem_inter.mpr ⟨hyr, hyh⟩
          rw [hroot] at this
          exact Finset.notMem_empty y this
        · intro a ha
          rcases Write.mem_retained hw hreadOld (Multiset.mem_toFinset.mp ha) with h | h
          · exact hhw.hiddenOf_hidden_of_mem hmem a (Multiset.mem_add.mpr (Or.inr h))
          · exact hretNew a h
      refine ⟨b, root, hget, hwfOut, hal, hmb, hsb, ?_, ?_, hhid⟩
      · intro hAnon
        rw [hnamed] at hAnon
        cases hAnon
      · intro houter
        exact (Nat.not_le_of_gt hlt houter).elim

end BorrowCheck.LLBCA

end
