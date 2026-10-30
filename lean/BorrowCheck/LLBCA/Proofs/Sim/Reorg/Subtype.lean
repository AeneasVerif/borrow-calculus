module

public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.RetargetComplete
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeHiddenSeg
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedEndTransport
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinctNodup
public import BorrowCheck.LLBCA.Proofs.RetargetBotTargets

@[expose] public section

namespace BorrowCheck.LLBCA

private inductive NamespaceAtom where
  | literal (lit : BC.Literal.Val)
  | symbolic (s : SymbolId) (lit : BC.Literal.Val)
  | conditional (s : SymbolId) (b : Bool)

/-- Physical scalar observations only; embedded BC annotations are not children. -/
private def Value.namespaceAtoms : Value → List NamespaceAtom
  | .lit none lv => [.literal lv.lit]
  | .lit (some (s, _)) lv => [.literal lv.lit, .symbolic s lv.lit]
  | .ifThenElse s b v _ _ => .conditional s b :: v.namespaceAtoms
  | .tuple vs | .adt _ _ _ _ _ vs _ => vs.flatMap Value.namespaceAtoms
  | .var _ v | .box v | .mutBorrow _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _
  | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v _ | .activatedResBorrow _ _ _ _ v
  | .cyclicResLoan _ _ _ _ _ _ _ v | .ghost v _ => v.namespaceAtoms
  | .bot ov _ =>
      match ov with
      | none => []
      | some v => v.namespaceAtoms
  | .deadMutBorrow .. | .deadShrBorrow .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. | .fnPtr .. => []

private theorem Subtype.namespaceAtoms {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ v v') :
    v'.namespaceAtoms ⊆ v.namespaceAtoms := by
  apply Subtype.rec (t := h)
    (motive := fun _ _ v v' _ => v'.namespaceAtoms ⊆ v.namespaceAtoms)
  case refl =>
    intros
    subst_vars
    exact List.Subset.refl _
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ a ha
    exact ih₀ (ih₁ ha)
  case literalValue | shrBorrow
    | mutLoan | cyclicMutLoan | resBorrow
    | cyclicResBorrow | botBotEmpty
    | activatedResBorrowRight | activatedResLoanRight | fnPtr =>
      intros
      subst_vars
      simpa only [Value.namespaceAtoms] using List.Subset.refl _
  case cyclicMutBorrow | cyclicResLoan =>
      intros
      subst_vars
      rename_i ih
      simpa only [Value.namespaceAtoms] using ih
  case deadMutBorrow =>
      intro Α Λ v v' α β τ_p_0 p p' τ_c_0 c c' ηs hv hv' hg hp hc
      subst_vars
      simp only [Value.namespaceAtoms, List.Subset.refl]
  case deadShrBorrow =>
      intro Α Λ v v' α β τ₀ τ τ' hv hv' hg hs
      subst_vars
      simp only [Value.namespaceAtoms, List.Subset.refl]
  case mutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | box | bot
    | botBotValue | virtualMutLoanRight | fakeMutLoanRight | shrLoanRight
    | activatedResBorrow | activatedResLoan | resLoan
    | fakeMutLoanDeadLeft | shrLoanDeadLeft
    | activatedResBorrowLeft | activatedResLoanLeft | ghost =>
      intros
      subst_vars
      simp only [Value.namespaceAtoms]
      assumption
  case virtualMutLoanDeadLeft =>
      intro Α Λ v v' inner α₀ α f fs vl hv hd hlen hstart hend hsteps htypes ih
      subst hv
      have hchain (k : Nat) (hk : k < vl.length) :
          vl[k].namespaceAtoms ⊆ vl[0].namespaceAtoms := by
        induction k with
        | zero => exact List.Subset.refl _
        | succ k ihk =>
            intro a ha
            exact ihk (by omega) (ih k (by omega) ha)
      simpa only [Value.namespaceAtoms, hstart, hend] using
        hchain (f :: fs).length (by omega)
  case tuple =>
      intro Α Λ v v' vs vs' hv hv' hlen hi ih
      subst_vars
      simp only [Value.namespaceAtoms]
      intro a ha
      obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case adt =>
      intros
      subst_vars
      rename_i ih
      simp only [Value.namespaceAtoms]
      intro a ha
      obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case symbolicElim =>
      intros
      subst_vars
      simp only [Value.namespaceAtoms, List.Subset.refl]
  case symbolicSubtype =>
      intros
      subst_vars
      rename_i ih
      simp only [Value.namespaceAtoms] at ih ⊢
      have he := ih (List.mem_singleton_self _)
      simp only [List.mem_singleton, NamespaceAtom.literal.injEq] at he
      simp only [he, List.Subset.refl]
  case ifThenElse =>
      intros
      subst_vars
      rename_i ih
      simp only [Value.namespaceAtoms]
      exact List.cons_subset_cons _ ih

private def NamespaceAtom.At : NamespaceAtom → Value → Prop
  | .literal l, .lit _ lv => l = lv.lit
  | .symbolic s l, .lit (some (s', _)) lv => s = s' ∧ l = lv.lit
  | .conditional s b, .ifThenElse s' b' _ _ _ => s = s' ∧ b = b'
  | _, _ => False

private theorem namespaceRead_prepend {v inner : Value} {a : NamespaceAtom}
    {e : PathElem} (hr : Read v [e] inner)
    (h : ∃ P w, Read inner P w ∧ a.At w) :
    ∃ P w, Read v P w ∧ a.At w := by
  obtain ⟨P, w, hw, ha⟩ := h
  exact ⟨[e] ++ P, w, hr.append hw, ha⟩

private theorem Value.namespaceAtoms_read {v : Value} {a : NamespaceAtom}
    (ha : a ∈ v.namespaceAtoms) : ∃ P w, Read v P w ∧ a.At w := by
  induction hn : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit q lv =>
          cases q with
          | none =>
              simp only [Value.namespaceAtoms, List.mem_singleton] at ha
              subst a
              exact ⟨[], _, .base rfl rfl, rfl⟩
          | some tag =>
              obtain ⟨s, vis⟩ := tag
              simp only [Value.namespaceAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact ⟨[], _, .base rfl rfl, rfl⟩
              · exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
      | ifThenElse s b inner τ_i_0 τ =>
          simp only [Value.namespaceAtoms, List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
          · exact namespaceRead_prepend (.ifThenElse rfl rfl (.base rfl rfl))
              (ih (sizeOf inner) (by simp at hn; omega) ha rfl)
      | var name inner =>
          exact namespaceRead_prepend (.var rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | box inner =>
          exact namespaceRead_prepend (.derefBox rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | mutBorrow ℓ α₀ α p₀ p inner =>
          exact namespaceRead_prepend (.derefMutBorrow rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c inner =>
          exact namespaceRead_prepend (.cyclicMutBorrow rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | virtualMutLoan α₀ α inner f fs =>
          exact namespaceRead_prepend (.virtualMutLoan rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | fakeMutLoan α inner =>
          exact namespaceRead_prepend (.fakeMutLoan rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | shrLoan vis ℓ α inner =>
          exact namespaceRead_prepend (.shrLoan rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | resLoan res ℓ α₀ α p inner vis β₀ β f fs =>
          exact namespaceRead_prepend (.resLoan rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | activatedResLoan α p c β f inner =>
          exact namespaceRead_prepend (.activatedResLoan rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | activatedResBorrow α p β f inner =>
          exact namespaceRead_prepend (.activatedResBorrow rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | ghost inner ηs =>
          exact namespaceRead_prepend (.ghost rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | cyclicResLoan vis ℓ Α_c β₀ β f fs inner =>
          exact namespaceRead_prepend (.cyclicResLoan rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | deadMutBorrow α τ_p_0 p τ_c_0 c => simp [Value.namespaceAtoms] at ha
      | deadShrBorrow α τ₀ τ => simp [Value.namespaceAtoms] at ha
      | bot ov τ =>
          cases ov with
          | none => simp [Value.namespaceAtoms] at ha
          | some inner =>
              exact namespaceRead_prepend (.bot rfl rfl (.base rfl rfl))
                (ih (sizeOf inner) (by simp at hn; omega)
                  (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | tuple vs =>
          simp only [Value.namespaceAtoms, List.mem_flatMap] at ha
          obtain ⟨inner, hm, ha⟩ := ha
          have hs := List.sizeOf_lt_of_mem hm
          obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
          exact namespaceRead_prepend
            (.fieldTuple rfl (by simpa only [he] using List.getElem?_eq_getElem hi)
              rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega) ha rfl)
      | adt T c cons αs ts vs =>
          simp only [Value.namespaceAtoms, List.mem_flatMap] at ha
          obtain ⟨inner, hm, ha⟩ := ha
          have hs := List.sizeOf_lt_of_mem hm
          obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
          exact namespaceRead_prepend
            (.fieldAdt rfl (by simpa only [he] using List.getElem?_eq_getElem hi)
              rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega) ha rfl)
      | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
          simp [Value.namespaceAtoms] at ha

private theorem Read.namespaceAtoms {v w : Value} {P : PathElems}
    (hr : Read v P w) : w.namespaceAtoms ⊆ v.namespaceAtoms := by
  induction hr with
  | base hp hw => subst_vars; exact List.Subset.refl _
  | var hv hp hi ih | derefBox hv hp hi ih | derefMutBorrow hv hp hi ih
  | cyclicMutBorrow hv hp hi ih | virtualMutLoan hv hp hi ih
  | fakeMutLoan hv hp hi ih | bot hv hp hi ih | shrLoan hv hp hi ih
  | resLoan hv hp hi ih | activatedResLoan hv hp hi ih
  | activatedResBorrow hv hp hi ih | cyclicResLoan hv hp hi ih | ghost hv hp hi ih =>
      subst_vars
      simpa only [Value.namespaceAtoms] using ih
  | ifThenElse hv hp hi ih =>
      subst_vars
      simp only [Value.namespaceAtoms]
      intro a ha
      exact List.mem_cons_of_mem _ (ih ha)
  | fieldTuple hv hg hp hi ih | fieldAdt hv hg hp hi ih =>
      subst_vars
      simp only [Value.namespaceAtoms]
      intro a ha
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hg, ih ha⟩

private theorem Path.disjoint_of_projs {i : Nat}
    {P Q : PathElems} (h : PathElems.Disjoint P Q) :
    Path.Disjoint ⟨i, P⟩ ⟨i, Q⟩ := by
  exact ⟨fun hprefix => h.1 hprefix.2,
    fun hprefix => h.2 hprefix.2⟩

private theorem Read.sharedLoan_mem_loanSet
    {v : Value} {Q : PathElems} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value}
    (hread : Read v Q (.shrLoan vis ℓ α v_inner)) :
    ℓ ∈ v.loanSet := by
  have hmem := hread.loans_subset ℓ (by simp [Value.loans])
  simpa [Value.loanSet] using hmem

private theorem EnvRead.projs_comparable_of_branches
    {Ω : Env} {π π' : Path} {v v' : Value}
    (hread : EnvRead Ω π v) (hread' : EnvRead Ω π' v')
    (hpos : π.pos = π'.pos)
    (hbranches :
      PathElems.branches π.projs <+:
          PathElems.branches π'.projs ∨
        PathElems.branches π'.projs <+:
          PathElems.branches π.projs) :
    π.projs <+: π'.projs ∨ π'.projs <+: π.projs := by
  cases hread with
  | @base source hlook hinner =>
      cases hread' with
      | @base source' hlook' hinner' =>
          rw [hpos] at hlook
          rw [hlook'] at hlook
          injection hlook with hsource
          subst source'
          exact hinner.comparable_of_branches_comparable
            hinner' hbranches

private theorem Path.disjoint_of_transport
    {Ω : Env} {π π' ρ ρ' : Path} {v v' : Value}
    (hdisjoint : Path.Disjoint π π')
    (hread : EnvRead Ω π v) (hread' : EnvRead Ω π' v')
    (hpos : ρ.pos = π.pos) (hpos' : ρ'.pos = π'.pos)
    (hbranches :
      PathElems.branches ρ.projs =
        PathElems.branches π.projs)
    (hbranches' :
      PathElems.branches ρ'.projs =
        PathElems.branches π'.projs) :
    Path.Disjoint ρ ρ' := by
  by_cases hposTarget : ρ.pos = ρ'.pos
  · have hposSource : π.pos = π'.pos := by
      rw [← hpos, ← hpos']
      exact hposTarget
    have hnotComparable :
        ¬ (ρ.projs <+: ρ'.projs ∨
          ρ'.projs <+: ρ.projs) := by
      intro hcomparable
      have hbranchComparable :=
        PathElems.branches_comparable_of_comparable hcomparable
      have hsourceBranches :
          PathElems.branches π.projs <+:
              PathElems.branches π'.projs ∨
            PathElems.branches π'.projs <+:
              PathElems.branches π.projs := by
        rw [← hbranches, ← hbranches']
        exact hbranchComparable
      have hsourceComparable :=
        EnvRead.projs_comparable_of_branches
          hread hread' hposSource hsourceBranches
      rcases hsourceComparable with hprefix | hprefix
      · exact hdisjoint.1 ⟨hposSource, hprefix⟩
      · exact hdisjoint.2 ⟨hposSource.symm, hprefix⟩
    exact ⟨fun hprefix =>
      hnotComparable (Or.inl hprefix.2),
      fun hprefix =>
        hnotComparable (Or.inr hprefix.2)⟩
  · exact Path.disjoint_of_pos_ne hposTarget

private theorem Read.mutLoan_path_eq_nil
    {P : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (hread : Read (.mutLoan vis ℓ α₀ α τ_f τs) P v) :
    P = [] := by
  cases hread with
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | ghost hv => cases hv
  | base hpath _ => exact hpath
  | var hvalue _ _ => simp at hvalue
  | derefBox hvalue _ _ => simp at hvalue
  | derefMutBorrow hvalue _ _ => simp at hvalue
  | virtualMutLoan hvalue _ _ => simp at hvalue
  | fakeMutLoan hvalue _ _ => simp at hvalue
  | bot hvalue _ _ => simp at hvalue
  | shrLoan hvalue _ _ => simp at hvalue
  | fieldTuple hvalue _ _ _ => simp at hvalue

  | fieldAdt hvalue _ _ _ => simp at hvalue

  | cyclicMutBorrow hvalue _ _ => simp at hvalue
  | ifThenElse hvalue => cases hvalue
private theorem Read.mutLoan_paths_eq_of_comparable
    {v : Value} {P Q : PathElems} {vis vis' : Bool} {ℓ : LoanId}
    {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hread : Read v P (.mutLoan vis ℓ α₀ α τ_f τs))
    (hread' : Read v Q (.mutLoan vis' ℓ α'₀ α' τ'_f τs'))
    (hcomparable : P <+: Q ∨ Q <+: P) :
    Q = P := by
  rcases hcomparable with hprefix | hprefix
  · obtain ⟨suffix, hQ⟩ :=
      PathElems.isPrefix_exists_append hprefix
    subst Q
    obtain ⟨mid, hprefixRead, hsuffixRead⟩ := hread'.split
    have hmid := Read.det hprefixRead hread
    subst mid
    have hsuffix := Read.mutLoan_path_eq_nil hsuffixRead
    subst suffix
    simp
  · obtain ⟨suffix, hP⟩ :=
      PathElems.isPrefix_exists_append hprefix
    subst P
    obtain ⟨mid, hprefixRead, hsuffixRead⟩ := hread.split
    have hmid := Read.det hprefixRead hread'
    subst mid
    have hsuffix := Read.mutLoan_path_eq_nil hsuffixRead
    subst suffix
    simp

theorem EnvRead.mutLoan_paths_eq_of_branches
    {Ω : Env} {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
    {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hread : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs))
    (hread' : EnvRead Ω π' (.mutLoan vis' ℓ α'₀ α' τ'_f τs'))
    (hpos : π.pos = π'.pos)
    (hbranches :
      PathElems.branches π.projs =
        PathElems.branches π'.projs) :
    π' = π := by
  cases hread with
  | @base source hlook hinner =>
      cases hread' with
      | @base source' hlook' hinner' =>
          rw [hpos] at hlook
          rw [hlook'] at hlook
          injection hlook with hsource
          subst source'
          have hbranchComparable :
              PathElems.branches π.projs <+:
                  PathElems.branches π'.projs ∨
                PathElems.branches π'.projs <+:
                  PathElems.branches π.projs := by
            exact Or.inl (hbranches ▸ List.prefix_refl _)
          have hcomparable :=
            hinner.comparable_of_branches_comparable
              hinner' hbranchComparable
          have hprojs :=
            Read.mutLoan_paths_eq_of_comparable
              hinner hinner' hcomparable
          exact congrArg₂ Path.mk hpos.symm hprojs

theorem EnvRead.mutBorrow_paths_eq_of_trace
    {Ω : Env} {π π' : Path} {ℓ : LoanId}
    {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Value} {v_c v'_c : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hread' : EnvRead Ω π' (.mutBorrow ℓ α'₀ α' τ'_p_0 τ'_p v'_c))
    (hpos : π.pos = π'.pos)
    (htrace :
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs) :
    π' = π := by
  cases hread with
  | @base source hlook hinner =>
      cases hread' with
      | @base source' hlook' hinner' =>
          rw [hpos] at hlook
          rw [hlook'] at hlook
          injection hlook with hsource
          subst source'
          have hbranches :=
            PathElems.branches_eq_of_borrowTrace_eq htrace
          have hbranchComparable :
              PathElems.branches π.projs <+:
                  PathElems.branches π'.projs ∨
                PathElems.branches π'.projs <+:
                  PathElems.branches π.projs := by
            exact Or.inl (hbranches.symm ▸ List.prefix_refl _)
          have hcomparable :=
            hinner.comparable_of_branches_comparable
              hinner' hbranchComparable
          have hprojs :=
            Read.mutBorrow_paths_eq_of_comparable_trace
              hinner hinner' hcomparable htrace
          exact congrArg₂ Path.mk hpos.symm hprojs

/-! ### Path uniqueness for the cyclic constructors

A cyclic mutable loan is a leaf, exactly like an ordinary mutable loan, so the
`branches` argument of `EnvRead.mutLoan_paths_eq_of_branches` transfers
verbatim. A cyclic mutable borrow is entered through `cycle`, which
`PathElem.borrowTrace?` counts exactly as `deref`, so the `borrowTrace`
argument of `EnvRead.mutBorrow_paths_eq_of_trace` transfers verbatim too. -/

private theorem Read.cyclicMutLoan_path_eq_nil
    {P : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (hread : Read (.cyclicMutLoan vis ℓ Α_c α τ_f τs) P v) :
    P = [] := by
  cases P with
  | nil => rfl
  | cons e P =>
      rw [Read.cons_iff] at hread
      obtain ⟨child, hchild, _⟩ := hread
      simp [Value.childAt] at hchild

private theorem Read.cyclicMutLoan_paths_eq_of_comparable
    {v : Value} {P Q : PathElems} {vis vis' : Bool} {ℓ : LoanId}
    {α α' : Option Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hread : Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hread' : Read v Q (.cyclicMutLoan vis' ℓ Α_c' α' τ'_f τs'))
    (hcomparable : P <+: Q ∨ Q <+: P) :
    Q = P := by
  rcases hcomparable with hprefix | hprefix
  · obtain ⟨suffix, hQ⟩ := PathElems.isPrefix_exists_append hprefix
    subst Q
    obtain ⟨mid, hprefixRead, hsuffixRead⟩ := hread'.split
    have hmid := Read.det hprefixRead hread
    subst mid
    have hsuffix := Read.cyclicMutLoan_path_eq_nil hsuffixRead
    subst suffix
    simp
  · obtain ⟨suffix, hP⟩ := PathElems.isPrefix_exists_append hprefix
    subst P
    obtain ⟨mid, hprefixRead, hsuffixRead⟩ := hread.split
    have hmid := Read.det hprefixRead hread'
    subst mid
    have hsuffix := Read.cyclicMutLoan_path_eq_nil hsuffixRead
    subst suffix
    simp

theorem EnvRead.cyclicMutLoan_paths_eq_of_branches
    {Ω : Env} {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
    {α α' : Option Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hread' : EnvRead Ω π' (.cyclicMutLoan vis' ℓ Α_c' α' τ'_f τs'))
    (hpos : π.pos = π'.pos)
    (hbranches :
      PathElems.branches π.projs = PathElems.branches π'.projs) :
    π' = π := by
  cases hread with
  | @base source hlook hinner =>
      cases hread' with
      | @base source' hlook' hinner' =>
          rw [hpos] at hlook
          rw [hlook'] at hlook
          injection hlook with hsource
          subst source'
          have hbranchComparable :
              PathElems.branches π.projs <+:
                  PathElems.branches π'.projs ∨
                PathElems.branches π'.projs <+:
                  PathElems.branches π.projs :=
            Or.inl (hbranches ▸ List.prefix_refl _)
          have hcomparable :=
            hinner.comparable_of_branches_comparable hinner' hbranchComparable
          have hprojs :=
            Read.cyclicMutLoan_paths_eq_of_comparable
              hinner hinner' hcomparable
          exact congrArg₂ Path.mk hpos.symm hprojs

private theorem Read.cyclicMutBorrow_nonempty_borrowTrace
    {P : PathElems} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c r : Value}
    (hread : Read (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) P r)
    (hne : P ≠ []) :
    PathElems.borrowTrace P ≠ [] := by
  cases P with
  | nil => exact (hne rfl).elim
  | cons e P =>
      rw [Read.cons_iff] at hread
      obtain ⟨child, hchild, hinner⟩ := hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle => simp
      | field _ => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild

/-- The only way out of a cyclic mutable borrow is `cycle`. -/
private theorem Read.cyclicMutBorrow_head
    {e : PathElem} {P : PathElems} {ℓ : LoanId}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c r : Value}
    (hread : Read (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) (e :: P) r) :
    e = PathElem.cycle := by
  rw [Read.cons_iff] at hread
  obtain ⟨child, hchild, _⟩ := hread
  cases e with
  | var => simp [Value.childAt] at hchild
  | deref => simp [Value.childAt] at hchild
  | loan => simp [Value.childAt] at hchild
  | bot => simp [Value.childAt] at hchild
  | cycle => rfl
  | field i => simp [Value.childAt] at hchild
  | ifThenElse => simp [Value.childAt] at hchild

private theorem Read.cyclicMutBorrow_paths_eq_of_comparable_trace
    {v : Value} {P Q : PathElems} {ℓ : LoanId}
    {α α' : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value}
    {v_c v'_c : Value}
    (hread : Read v P (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hread' : Read v Q (.cyclicMutBorrow ℓ Α_c' α' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c))
    (hcomparable : P <+: Q ∨ Q <+: P)
    (htrace :
      PathElems.borrowTrace Q = PathElems.borrowTrace P) :
    Q = P := by
  rcases hcomparable with hprefix | hprefix
  · obtain ⟨suffix, hQ⟩ := PathElems.isPrefix_exists_append hprefix
    subst Q
    obtain ⟨mid, hprefixRead, hsuffixRead⟩ := hread'.split
    have hmid := Read.det hprefixRead hread
    subst mid
    have htraceSuffix : PathElems.borrowTrace suffix = [] := by
      rw [PathElems.borrowTrace_append] at htrace
      have happend :
          PathElems.borrowTrace P ++ PathElems.borrowTrace suffix =
            PathElems.borrowTrace P ++ [] := by
        simpa using htrace
      exact List.append_right_injective _ happend
    by_cases hsuffix : suffix = []
    · subst suffix; simp
    · exact (Read.cyclicMutBorrow_nonempty_borrowTrace
        hsuffixRead hsuffix htraceSuffix).elim
  · obtain ⟨suffix, hP⟩ := PathElems.isPrefix_exists_append hprefix
    subst P
    obtain ⟨mid, hprefixRead, hsuffixRead⟩ := hread.split
    have hmid := Read.det hprefixRead hread'
    subst mid
    have htraceSuffix : PathElems.borrowTrace suffix = [] := by
      rw [PathElems.borrowTrace_append] at htrace
      have happend :
          PathElems.borrowTrace Q ++ PathElems.borrowTrace suffix =
            PathElems.borrowTrace Q ++ [] := by
        simpa using htrace.symm
      exact List.append_right_injective _ happend
    by_cases hsuffix : suffix = []
    · subst suffix; simp
    · exact (Read.cyclicMutBorrow_nonempty_borrowTrace
        hsuffixRead hsuffix htraceSuffix).elim

theorem EnvRead.cyclicMutBorrow_paths_eq_of_trace
    {Ω : Env} {π π' : Path} {ℓ : LoanId}
    {α α' : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value}
    {v_c v'_c : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hread' : EnvRead Ω π' (.cyclicMutBorrow ℓ Α_c' α' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c))
    (hpos : π.pos = π'.pos)
    (htrace :
      PathElems.borrowTrace π'.projs = PathElems.borrowTrace π.projs) :
    π' = π := by
  cases hread with
  | @base source hlook hinner =>
      cases hread' with
      | @base source' hlook' hinner' =>
          rw [hpos] at hlook
          rw [hlook'] at hlook
          injection hlook with hsource
          subst source'
          have hbranches := PathElems.branches_eq_of_borrowTrace_eq htrace
          have hbranchComparable :
              PathElems.branches π.projs <+:
                  PathElems.branches π'.projs ∨
                PathElems.branches π'.projs <+:
                  PathElems.branches π.projs :=
            Or.inl (hbranches.symm ▸ List.prefix_refl _)
          have hcomparable :=
            hinner.comparable_of_branches_comparable hinner' hbranchComparable
          have hprojs :=
            Read.cyclicMutBorrow_paths_eq_of_comparable_trace
              hinner hinner' hcomparable htrace
          exact congrArg₂ Path.mk hpos.symm hprojs

/-- A cyclic mutable loan whose `branches` sit below those of a cyclic mutable
    borrow in the same binding lies *inside* that borrow, behind its `cycle`
    step. This is a general fact about paths: the loan is a leaf and the only
    way out of the borrow is `cycle`. -/
private theorem EnvRead.cyclicMutBorrow_contains_of_branches_prefix
    {Ω : Env} {π_b π_l : Path} {ℓ ℓ' : LoanId} {vis : Bool}
    {α β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis ℓ' Α_c α τ_f τs))
    (hpos : π_b.pos = π_l.pos)
    (hpre : PathElems.branches π_b.projs <+: PathElems.branches π_l.projs) :
    Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l := by
  cases hborrow with
  | @base source hlook hinner =>
      cases hloan with
      | @base source' hlook' hinner' =>
          rw [hpos] at hlook
          rw [hlook'] at hlook
          injection hlook with hsource
          subst source'
          have hcomparable :=
            hinner.comparable_of_branches_comparable hinner' (Or.inl hpre)
          rcases hcomparable with hprefix | hprefix
          · obtain ⟨suffix, hQ⟩ := PathElems.isPrefix_exists_append hprefix
            obtain ⟨mid, hprefixRead, hsuffixRead⟩ :=
              (hQ ▸ hinner' : Read source (π_b.projs ++ suffix) _).split
            have hmid := Read.det hprefixRead hinner
            subst mid
            cases suffix with
            | nil =>
                have := Read.det hsuffixRead (Read.base rfl rfl)
                simp at this
            | cons e suffix =>
                have he := Read.cyclicMutBorrow_head hsuffixRead
                subst he
                refine ⟨hpos, ?_⟩
                show π_b.projs ++ [PathElem.cycle] <+: π_l.projs
                rw [hQ]
                simp
          · obtain ⟨suffix, hQ⟩ := PathElems.isPrefix_exists_append hprefix
            obtain ⟨mid, hprefixRead, hsuffixRead⟩ :=
              (hQ ▸ hinner : Read source (π_l.projs ++ suffix) _).split
            have hmid := Read.det hprefixRead hinner'
            subst mid
            have hsuffixNil := Read.cyclicMutLoan_path_eq_nil hsuffixRead
            subst suffix
            have := Read.det hsuffixRead (Read.base rfl rfl)
            simp at this

private theorem EnvSubtype.update {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {i : Nat} {b : Binder} {v out : Value}
    (hget : Ω.bindings[i]? = some (b, v))
    (hsub : Subtype D Δ (.ext Γ) ∅ Ω.loanSet v out) :
    EnvSubtype D Δ (.ext Γ) Ω (Ω.update i out) :=
  EnvSubtypeAux.update Ω.elems Ω.loanSet i b v out hget hsub
    (fun _ hp => Env.loanSet_subset_of_mem_bindings hp)

theorem Env.update_prefix_head
    (pre tail : List EnvElem)
    (b : Binder) (v out : Value) :
    (⟨pre ++ .binding b v :: tail⟩ : Env).update
        (Env.mk pre).bindings.length out =
      ⟨pre ++ .binding b out :: tail⟩ := by
  unfold Env.update
  induction pre with
  | nil => simp [Env.updateElems]
  | cons e rest ih =>
      cases e with
      | frame => simpa [Env.updateElems] using ih
      | binding b0 w0 => simpa [Env.updateElems] using ih

/-- Recover the checked per-binding retargets from the freshness-threaded chain. -/
theorem RetargetedBindings.forall₂ {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (Binder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target) :
    List.Forall₂ (BindingRetargets D Δ Γ Ω) source target := by
  induction h with
  | nil => exact .nil
  | cons hhead _ _ _ ih => exact .cons hhead ih

def BindingsSharedLoanUnique
    (bindings : List (Binder × Value)) : Prop :=
  ∀ {i i' : Nat} {source target : Binder × Value}
    {Q Q' : PathElems} {vis vis' : Bool} {ℓ : LoanId}
    {α α' : Option Lifetime} {v v' : Value},
    bindings[i]? = some source →
    bindings[i']? = some target →
    Read source.2 Q (.shrLoan vis ℓ α v) →
    Read target.2 Q' (.shrLoan vis' ℓ α' v') →
    i' = i ∧ Q' = Q

private theorem RetargetedBindings.sharedLoanOriginOrFresh {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (Binder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target)
    {i : Nat} {targetBinding : Binder × Value}
    {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v : Value}
    (hget : target[i]? = some targetBinding)
    (hread : Read targetBinding.2 Q (.shrLoan vis ℓ α v)) :
    (∃ (sourceBinding : Binder × Value)
        (Q₀ : PathElems) (vis₀ : Bool) (β : Option Lifetime) (w : Value),
      source[i]? = some sourceBinding ∧
      Read sourceBinding.2 Q₀ (.shrLoan vis₀ ℓ β w) ∧
      PathElems.branches Q₀ = PathElems.branches Q) ∨
    ℓ ∉ Λ := by
  induction h generalizing i targetBinding Q vis ℓ α v with
  | nil =>
      simp at hget
  | @cons Λ sourceHead targetHead sourceTail targetTail
      hhead _ hsub htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst targetBinding
          rcases hsub.sharedLoanOriginOrFresh hread with
            ⟨Q₀, vis₀, β, w, hsource, hbranches⟩ | hfresh
          · exact Or.inl ⟨sourceHead, Q₀, vis₀, β, w,
              rfl, hsource, hbranches⟩
          · exact Or.inr hfresh
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          rcases ih hget hread with horigin | hfresh
          · rcases horigin with
              ⟨sourceBinding, Q₀, vis₀, β, w,
                hsourceGet, hsourceRead, hbranches⟩
            exact Or.inl ⟨sourceBinding, Q₀, vis₀, β, w,
              by
                simp only [List.getElem?_cons_succ]
                exact hsourceGet,
              hsourceRead, hbranches⟩
          · exact Or.inr (fun hmem =>
              hfresh (Finset.mem_union_left _ hmem))

private theorem RetargetedBindings.getElem?_source {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (Binder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target) :
    ∀ {i : Nat} {sourceBinding : Binder × Value},
      source[i]? = some sourceBinding →
      ∃ (targetBinding : Binder × Value)
        (Λ' : Finset LoanId),
        target[i]? = some targetBinding ∧
        BindingRetargets D Δ Γ Ω sourceBinding targetBinding ∧
        Subtype D Δ (.ext Γ) ∅ Λ' sourceBinding.2 targetBinding.2 := by
  intro i sourceBinding hget
  induction h generalizing i sourceBinding with
  | nil =>
      simp at hget
  | @cons Λ sourceHead targetHead sourceTail targetTail
      hhead _ hsub htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst sourceBinding
          exact ⟨targetHead, Λ, rfl, hhead, hsub⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨targetBinding, Λ', htarget,
              hrel, hsub'⟩ := ih hget
          exact ⟨targetBinding, Λ',
            by
              simp only [List.getElem?_cons_succ]
              exact htarget,
            hrel, hsub'⟩

private theorem RetargetedBindings.sharedLoanUnique {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (Binder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target)
    (hsource : BindingsSharedLoanUnique source)
    (hloans : ∀ p ∈ source, p.2.loanSet ⊆ Λ) :
    BindingsSharedLoanUnique target := by
  induction h with
  | nil =>
      intro i i' sourceBinding targetBinding
        Q Q' visQ visQ' ℓ α α' v v' hget
      simp at hget
  | @cons Λ sourceHead targetHead sourceTail targetTail
      hhead _ hsub htail ih =>
      have hsourceHeadUnique : sourceHead.2.SharedLoanUnique := by
        intro Q Q' visQ visQ' ℓ α α' v v' hread hread'
        exact (hsource
          (i := 0) (i' := 0)
          (source := sourceHead) (target := sourceHead)
          rfl rfl hread hread').2
      have hsourceTailUnique :
          BindingsSharedLoanUnique sourceTail := by
        intro i i' sourceBinding targetBinding
          Q Q' visQ visQ' ℓ α α' v v' hget hget' hread hread'
        have hresult := hsource
          (i := i + 1) (i' := i' + 1)
          (source := sourceBinding) (target := targetBinding)
          (by simpa using hget)
          (by simpa using hget')
          hread hread'
        exact ⟨Nat.succ.inj hresult.1, hresult.2⟩
      have hloansTail :
          ∀ p ∈ sourceTail,
            p.2.loanSet ⊆ Λ ∪ targetHead.2.loanSet := by
        intro p hp
        exact Finset.Subset.trans
          (hloans p (List.mem_cons_of_mem _ hp))
          Finset.subset_union_left
      have htargetTailUnique :
          BindingsSharedLoanUnique targetTail := by
        intro i i' sourceBinding targetBinding
          Q Q' visQ visQ' ℓ α α' v v' hget hget' hread hread'
        exact (ih hsourceTailUnique hloansTail)
          hget hget' hread hread'
      have htargetHeadUnique : targetHead.2.SharedLoanUnique :=
        hsub.sharedLoanUnique_of_retarget hsourceHeadUnique
      intro i i' sourceBinding targetBinding
        Q Q' visQ visQ' ℓ α α' v v' hget hget' hread hread'
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst sourceBinding
          cases i' with
          | zero =>
              simp only [List.getElem?_cons_zero,
                Option.some.injEq] at hget'
              subst targetBinding
              exact ⟨rfl, htargetHeadUnique hread hread'⟩
          | succ i' =>
              simp only [List.getElem?_cons_succ] at hget'
              rcases hsub.sharedLoanOriginOrFresh hread with
                ⟨R₀, vis₀, β₀, w₀, hsourceHeadRead, hbranches₀⟩ |
                  hfreshHead
              · rcases htail.sharedLoanOriginOrFresh
                    hget' hread' with
                  ⟨sourceTailBinding, R₁, vis₁, β₁, w₁,
                    hsourceGet, hsourceTailRead, hbranches₁⟩ |
                    hfreshTail
                · have hresult := hsource
                    (i := 0) (i' := i' + 1)
                    (source := sourceHead)
                    (target := sourceTailBinding)
                    rfl (by simpa using hsourceGet)
                    hsourceHeadRead hsourceTailRead
                  simp at hresult
                · exact (hfreshTail
                    (Finset.mem_union_right _
                      hread.sharedLoan_mem_loanSet)).elim
              · rcases htail.sharedLoanOriginOrFresh
                    hget' hread' with
                  ⟨sourceTailBinding, R₁, vis₁, β₁, w₁,
                    hsourceGet, hsourceTailRead, hbranches₁⟩ |
                    hfreshTail
                · have hmem : ℓ ∈ Λ :=
                    hloans sourceTailBinding
                      (List.mem_cons_of_mem _
                        (List.mem_of_getElem? hsourceGet))
                      hsourceTailRead.sharedLoan_mem_loanSet
                  exact (hfreshHead hmem).elim
                · exact (hfreshTail
                    (Finset.mem_union_right _
                      hread.sharedLoan_mem_loanSet)).elim
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          cases i' with
          | zero =>
              simp only [List.getElem?_cons_zero,
                Option.some.injEq] at hget'
              subst targetBinding
              rcases hsub.sharedLoanOriginOrFresh hread' with
                ⟨R₀, vis₀, β₀, w₀, hsourceHeadRead, hbranches₀⟩ |
                  hfreshHead
              · rcases htail.sharedLoanOriginOrFresh
                    hget hread with
                  ⟨sourceTailBinding, R₁, vis₁, β₁, w₁,
                    hsourceGet, hsourceTailRead, hbranches₁⟩ |
                    hfreshTail
                · have hresult := hsource
                    (i := i + 1) (i' := 0)
                    (source := sourceTailBinding)
                    (target := sourceHead)
                    (by simpa using hsourceGet) rfl
                    hsourceTailRead hsourceHeadRead
                  simp at hresult
                · exact (hfreshTail
                    (Finset.mem_union_right _
                      hread'.sharedLoan_mem_loanSet)).elim
              · rcases htail.sharedLoanOriginOrFresh
                    hget hread with
                  ⟨sourceTailBinding, R₁, vis₁, β₁, w₁,
                    hsourceGet, hsourceTailRead, hbranches₁⟩ |
                    hfreshTail
                · have hmem : ℓ ∈ Λ :=
                    hloans sourceTailBinding
                      (List.mem_cons_of_mem _
                        (List.mem_of_getElem? hsourceGet))
                      hsourceTailRead.sharedLoan_mem_loanSet
                  exact (hfreshHead hmem).elim
                · exact (hfreshTail
                    (Finset.mem_union_right _
                      hread'.sharedLoan_mem_loanSet)).elim
          | succ i' =>
              simp only [List.getElem?_cons_succ] at hget'
              have hresult := htargetTailUnique
                hget hget' hread hread'
              exact ⟨congrArg Nat.succ hresult.1, hresult.2⟩

private theorem Env.WellFormed.bindingsSharedLoanUnique {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead) :
    BindingsSharedLoanUnique Ω.bindings := by
  intro i i' source target Q Q' visQ visQ' ℓ α α' v v'
    hget hget' hread hread'
  have hlook : Ω.lookup i = some source.2 := by
    unfold Env.lookup
    rw [hget]
    rfl
  have hlook' : Ω.lookup i' = some target.2 := by
    unfold Env.lookup
    rw [hget']
    rfl
  have heq := h.slUnique
    (EnvRead.base (π := ⟨i, Q⟩) hlook hread)
    (EnvRead.base (π := ⟨i', Q'⟩) hlook' hread')
  exact ⟨congrArg Path.pos heq,
    congrArg Path.projs heq⟩

private theorem Env.bindingLoanSet_subset
    {Ω : Env} {p : Binder × Value}
    (hp : p ∈ Ω.bindings) :
    p.2.loanSet ⊆ Ω.loanSet := by
  intro ℓ hℓ
  simp only [Env.loanSet, Env.loans, Value.loanSet,
    List.mem_toFinset] at hℓ ⊢
  exact List.mem_flatMap.mpr ⟨p, hp, hℓ⟩

private theorem RetargetedBindings.envSharedLoanUnique {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings) :
    ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {α α' : Option Lifetime} {v v' : Value},
      EnvRead Ω' π (.shrLoan vis ℓ α v) →
      EnvRead Ω' π' (.shrLoan vis' ℓ α' v') →
      π' = π := by
  have htargetUnique : BindingsSharedLoanUnique Ω'.bindings :=
    h.sharedLoanUnique
      hwf.toWellFormed.bindingsSharedLoanUnique
      (fun p hp => Env.bindingLoanSet_subset hp)
  intro π π' visπ visπ' ℓ α α' v v' hread hread'
  cases hread with
  | @base source hlook hinner =>
      cases hread' with
      | @base target hlook' hinner' =>
          obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
            Option.map_eq_some_iff.mp hlook
          obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
            Option.map_eq_some_iff.mp hlook'
          rw [← hsourceValue] at hinner
          rw [← htargetValue] at hinner'
          have hresult := htargetUnique
            hsourceGet htargetGet hinner hinner'
          exact congrArg₂ Path.mk hresult.1 hresult.2

/-- Lean-only: the bindings of a BC environment mention no hidden lifetime of `Γ` (outside
    layout annotations), as every type valid in `toBC(Γ)`. Proof-only. -/
def BCEnvHiddenFree (Γ : LftCtx) (Ω : BC.Env) : Prop :=
  ∀ p ∈ Ω.bindings, ∀ x ∈ p.2.lifetimes, x ∉ Γ.hidden

theorem BCEnvHiddenFree.of_toBC {Γ : LftCtx} {Ω : BC.Env}
    (h : BC.Env.AllValidLifetimes Γ.toBC Ω) : BCEnvHiddenFree Γ Ω :=
  fun p hp => LftCtx.not_hidden_of_toBC_allValid (h p hp)

/-- The hidden facts of a named binding of an environment satisfying the simulation
    invariant (`hidden_wf`): its BC image mentions no hidden lifetime, its hidden lifetimes
    are hidden in `Γ`, and its hidden lists are pairwise distinct. -/
theorem Env.SimInvariant.named_hidden {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {x : String}
    {v : Value} {π : Path} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hmem : (BC.Binder.named x, v) ∈ Ω.bindings) (hread : EnvRead Ω π v) :
    (∀ y ∈ v.toBC.lifetimes, y ∉ Γ.hidden) ∧ v.hiddenAdt ⊆ Γ.hidden ∧ v.HiddenDistinct ∧
      (∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) := by
  have hwf : HiddenWf D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  refine ⟨fun y hy hh => ?_, ?_, hwf.hiddenDistinct_of_mem hmem, hwf.hiddenOf_hidden_of_mem hmem⟩
  · have h := hwf.2.2 x v hmem
    have : y ∈ v.toBC.lifetimes ∩ Γ.hidden := Finset.mem_inter.mpr ⟨hy, hh⟩
    rw [h] at this
    exact Finset.notMem_empty _ this
  · exact (hread.hiddenAdt_subset.trans (Env.hiddenAdt_subset_hiddenOf Ω)).trans hwf.2.1.2.2

/-- Types mentioning no hidden lifetime avoid the hidden lifetimes of a value whose hidden
    lifetimes are hidden. -/
theorem disjoint_hiddenAdt_of_not_hidden {Γ : LftCtx} {τ : BC.Value} {v : Value}
    (hτ : ∀ x ∈ τ.lifetimes, x ∉ Γ.hidden) (hv : v.hiddenAdt ⊆ Γ.hidden) :
    Disjoint τ.lifetimes v.hiddenAdt :=
  Finset.disjoint_left.mpr fun x hx hxv => hτ x hx (hv hxv)

/-- Lean-only: the hidden facts of `hidden_wf` carried by a list of bindings: the hidden
    lifetimes of every value are hidden, and the BC image of a named value mentions none. -/
abbrev BindingsHiddenKept (Γ : LftCtx) (bs : List (Binder × Value)) : Prop :=
  (∀ p ∈ bs, ∀ a ∈ p.2.hiddenOf, a ∈ Γ.hidden) ∧
    (∀ x w, (.named x, w) ∈ bs → w.toBC.lifetimes ∩ Γ.hidden = ∅)

theorem BindingsHiddenKept.nil (Γ : LftCtx) : BindingsHiddenKept Γ [] :=
  ⟨fun _ hp => (List.not_mem_nil hp).elim, fun _ _ hm => (List.not_mem_nil hm).elim⟩

theorem BindingsHiddenKept.cons {Γ : LftCtx} {p : Binder × Value} {bs : List (Binder × Value)}
    (hp : ∀ a ∈ p.2.hiddenOf, a ∈ Γ.hidden)
    (hn : ∀ x, p.1 = .named x → p.2.toBC.lifetimes ∩ Γ.hidden = ∅)
    (h : BindingsHiddenKept Γ bs) : BindingsHiddenKept Γ (p :: bs) := by
  refine ⟨fun q hq => ?_, fun x w hm => ?_⟩
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact h.1 q hq
  · rcases List.mem_cons.mp hm with he | hm
    · subst he
      exact hn x rfl
    · exact h.2 x w hm

theorem BindingsHiddenKept.append {Γ : LftCtx} {l₁ l₂ : List (Binder × Value)}
    (h₁ : BindingsHiddenKept Γ l₁) (h₂ : BindingsHiddenKept Γ l₂) :
    BindingsHiddenKept Γ (l₁ ++ l₂) :=
  ⟨fun q hq => (List.mem_append.mp hq).elim (h₁.1 q) (h₂.1 q),
    fun x w hm => (List.mem_append.mp hm).elim (h₁.2 x w) (h₂.2 x w)⟩

theorem BindingsHiddenKept.of_hiddenWf {Γ : LftCtx} {Ω : Env} (h : HiddenWf D Γ Ω)
    {bs : List (Binder × Value)} (hbs : ∀ p ∈ bs, p ∈ Ω.bindings) : BindingsHiddenKept Γ bs :=
  ⟨fun p hp => h.hiddenOf_hidden_of_mem (hbs p hp), fun x w hm => h.named x w (hbs _ hm)⟩

/-- A subtype of `v` with the retained lists of `v` has its hidden lifetimes among those of
    `v` (`Subtype.hiddenAdtM_eq`). -/
theorem Subtype.hiddenOf_hidden_of_retained {Δ : TyVarCtx} {Γ : LftCtx} {Γx : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v out : Value} (hsub : Subtype D Δ Γx Α Λ v out)
    (hret : out.retained = v.retained) (hv : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    ∀ a ∈ out.hiddenOf, a ∈ Γ.hidden := by
  intro a ha
  unfold Value.hiddenOf at ha hv
  rcases Multiset.mem_add.mp ha with ha | ha
  · have hm : a ∈ v.hiddenAdt := (Value.mem_hiddenAdtM v).mp
      (hsub.hiddenAdtM_eq ▸ (Value.mem_hiddenAdtM out).mpr (Finset.mem_val.mp ha))
    exact hv a (Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr hm)))
  · rw [hret] at ha
    exact hv a (Multiset.mem_add.mpr (Or.inr ha))

/-- A subtype of `v` whose retained lists are hidden has its hidden lifetimes hidden when `v`
    has (`Subtype.hiddenAdtM_eq`). -/
theorem Subtype.hiddenOf_hidden_of_retained_hidden {Δ : TyVarCtx} {Γ : LftCtx}
    {Γx : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v out : Value}
    (hsub : Subtype D Δ Γx Α Λ v out) (hret : out.retained.toFinset ⊆ Γ.hidden)
    (hv : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    ∀ a ∈ out.hiddenOf, a ∈ Γ.hidden := by
  intro a ha
  unfold Value.hiddenOf at ha hv
  rcases Multiset.mem_add.mp ha with ha | ha
  · have hm : a ∈ v.hiddenAdt := (Value.mem_hiddenAdtM v).mp
      (hsub.hiddenAdtM_eq ▸ (Value.mem_hiddenAdtM out).mpr (Finset.mem_val.mp ha))
    exact hv a (Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr hm)))
  · exact hret (Multiset.mem_toFinset.mpr ha)

/-- The hidden facts of the bindings across the update of one root, from `hidden_wf` of the
    source. -/
theorem BindingsHiddenKept.update {Γ : LftCtx} {Ω : Env} (h : HiddenWf D Γ Ω) {i : Nat}
    {b : Binder} {old out : Value} (hget : Ω.bindings[i]? = some (b, old))
    (hout : ∀ a ∈ out.hiddenOf, a ∈ Γ.hidden)
    (hn : ∀ x, b = .named x → out.toBC.lifetimes ∩ Γ.hidden = ∅) :
    BindingsHiddenKept Γ (Ω.update i out).bindings := by
  rw [Env.bindings_update Ω i out hget]
  refine ⟨fun q hq => ?_, fun x w hm => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hq with hq | rfl
    · exact h.hiddenOf_hidden_of_mem hq
    · exact hout
  · rcases List.mem_or_eq_of_mem_set hm with hm | he
    · exact h.named x w hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hn x rfl

private theorem retargetBindingsAux {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (pre suffix post : List (Binder × Value))
    (targets : List (String × BC.Value))
    (Λ : Finset LoanId)
    (hD : D.WellFormed)
    (hΩΛ : Ω.loanSet ⊆ Λ)
    (hbindings : Ω.bindings = pre ++ suffix ++ post)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : List.Forall₂
      (fun p p' =>
        p.1 = p'.1 ∧ BC.Subtype D Δ.toBC Γ ∅ p.2 p'.2)
      (bindingsToBC suffix) targets)
    (hall : ∀ p ∈ targets, BC.Value.AllValidLifetimes Γ p.2)
    (hnh : ∀ p ∈ targets, ∀ x ∈ p.2.lifetimes, x ∉ Γ.hidden) :
    ∃ out,
      RetargetedBindings D Δ Γ Ω Λ suffix out ∧
      bindingsToBC out = targets ∧ BindingsHiddenKept Γ out := by
  have hwfH : HiddenWf D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  induction suffix generalizing pre targets Λ with
  | nil =>
      simp only [bindingsToBC] at hbc
      cases hbc
      exact ⟨[], .nil, rfl, .nil Γ⟩
  | cons head tail ih =>
      obtain ⟨b, v⟩ := head
      have hget : Ω.bindings[pre.length]? = some (b, v) := by
        rw [hbindings]
        simp [List.append_assoc]
      have hread : EnvRead Ω ⟨pre.length, []⟩ v :=
        EnvRead.base (by
          unfold Env.lookup
          rw [hget]
          rfl) (Read.base rfl rfl)
      have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
      have hal_v : Value.AllValidLifetimes Γ v :=
        hwf.allLive_of_envRead hread
      have hwt_v : Value.WellFormed D Δ Γ ∅ v :=
        hwf.bindingsWf (b, v) (List.mem_of_getElem? hget)
      have hmut_v : v.MutLoanLinked D Δ Γ :=
        hwt_v.mutLoanLinked (hD := hwf.declsWf)
      have hborrow_v : v.MutBorrowLinked D Δ Γ Ω :=
        hwf.mutBorrowLinked_of_envRead hread
      have hshared_v : v.SharedBorrowLinked D Δ Γ Ω :=
        hwf.sharedBorrowLinked_of_envRead hread
      cases hb : b with
      | anon =>
          have hbc_tail : List.Forall₂
              (fun p p' =>
                p.1 = p'.1 ∧ BC.Subtype D Δ.toBC Γ ∅ p.2 p'.2)
              (bindingsToBC tail) targets := by
            simpa [bindingsToBC, hb] using hbc
          have hbindings_tail :
              Ω.bindings = (pre ++ [(b, v)]) ++ tail ++ post := by
            simpa [List.append_assoc] using hbindings
          obtain ⟨out, hout, hto, hkept⟩ :=
            ih (pre ++ [(b, v)]) targets (Λ ∪ v.loanSet)
              (Finset.Subset.trans hΩΛ Finset.subset_union_left)
              hbindings_tail hbc_tail hall hnh
          exact ⟨(b, v) :: out,
            .cons
              ⟨hb.symm, fun _ hforget => hforget, .refl rfl, hal_v, hwt_v,
                hmut_v, hborrow_v, hshared_v⟩ (.refl v) (.refl rfl) hout,
            by simpa [bindingsToBC, hb] using hto,
            hkept.cons (hwfH.hiddenOf_hidden_of_mem (List.mem_of_getElem? hget))
              (fun x hx => by
                change b = .named x at hx
                rw [hb] at hx
                cases hx)⟩
      | named x =>
          simp only [bindingsToBC, List.filterMap_cons, hb] at hbc
          change List.Forall₂ _
            ((x, v.toBC) :: bindingsToBC tail) targets at hbc
          cases hbc with
          | cons hhead htail =>
              rename_i target targets
              obtain ⟨x', τ'⟩ := target
              obtain ⟨hx, hsub⟩ := hhead
              have hx' : x = x' := by
                simpa using hx
              subst x'
              have hal_target : BC.Value.AllValidLifetimes Γ τ' :=
                hall (x, τ') (by simp)
              have hmem : (BC.Binder.named x, v) ∈ Ω.bindings := by
                rw [← hb]
                exact List.mem_of_getElem? hget
              obtain ⟨hτh, hvh, hdist, hhidΓ⟩ := hinv.named_hidden hmem hread
              obtain ⟨out, hsub_out, hto_out, hal_out,
                  hwt_out, hmut_out, hborrow_out, hshared_out, hkeep_out, hret_out⟩ :=
                BorrowCheck.LLBCA.BC.Subtype.retargetValue
                  hsub hwf
                  rfl hal_v hwt_v hborrow_v hshared_v
                  (Finset.Subset.trans hread.loanSet_subset hΩΛ)
                  hal_target hD (disjoint_hiddenAdt_of_not_hidden hτh hvh)
                  (disjoint_hiddenAdt_of_not_hidden (hnh (x, τ') (by simp)) hvh) hdist hhidΓ
              have hsub_base : Subtype D Δ (.ext Γ) ∅ Ω.loanSet v out :=
                hsub_out.narrowLoans hΩΛ
              have hbindings_tail :
                  Ω.bindings = (pre ++ [(b, v)]) ++ tail ++ post := by
                simpa [List.append_assoc] using hbindings
              have hall_tail : ∀ p ∈ targets,
                  BC.Value.AllValidLifetimes Γ p.2 := by
                intro p hp
                exact hall p (by simp [hp])
              have hnh_tail : ∀ p ∈ targets, ∀ y ∈ p.2.lifetimes, y ∉ Γ.hidden :=
                fun p hp => hnh p (by simp [hp])
              obtain ⟨out_tail, hout_tail, hto_tail, hkept_tail⟩ :=
                ih (pre ++ [(b, v)]) targets
                  (Λ ∪ out.loanSet)
                  (Finset.Subset.trans hΩΛ
                    Finset.subset_union_left)
                  hbindings_tail htail hall_tail hnh_tail
              exact ⟨(b, out) :: out_tail,
                .cons
                  ⟨hb.symm, (by simp), hsub_base, hal_out, hwt_out,
                    hmut_out, hborrow_out, hshared_out⟩
                  hkeep_out hsub_out hout_tail,
                by
                  simp only [bindingsToBC, List.filterMap_cons, hb]
                  change (x, out.toBC) :: bindingsToBC out_tail =
                    (x, τ') :: targets
                  rw [hto_out, hto_tail],
                hkept_tail.cons (hsub_out.hiddenOf_hidden_of_retained hret_out hhidΓ)
                  (fun _ _ => by
                    change out.toBC.lifetimes ∩ Γ.hidden = ∅
                    rw [hto_out]
                    exact Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
                      hnh (x, τ') (by simp) z (Finset.mem_inter.mp hz).1
                        (Finset.mem_inter.mp hz).2)⟩

/-- The bindings past the first `Frame` are invisible to BC, so a retargeting of
    the whole environment must carry them through *unchanged*. This is exactly
    that identity retargeting: every obligation of `BindingRetargets` is
    discharged reflexively, and the well-formedness obligations come from the
    simulation invariant, as in the anonymous branch of `retargetBindingsAux`. -/
private theorem retargetBindingsIdAux {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (pre suffix : List (Binder × Value))
    (hbindings : Ω.bindings = pre ++ suffix)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∀ Λ : Finset LoanId, RetargetedBindings D Δ Γ Ω Λ suffix suffix := by
  induction suffix generalizing pre with
  | nil =>
      intro _
      exact .nil
  | cons head tail ih =>
      obtain ⟨b, v⟩ := head
      have hget : Ω.bindings[pre.length]? = some (b, v) := by
        rw [hbindings]
        simp
      have hread : EnvRead Ω ⟨pre.length, []⟩ v :=
        EnvRead.base (by
          unfold Env.lookup
          rw [hget]
          rfl) (Read.base rfl rfl)
      have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
      have hal_v : Value.AllValidLifetimes Γ v :=
        hwf.allLive_of_envRead hread
      have hwt_v : Value.WellFormed D Δ Γ ∅ v :=
        hwf.bindingsWf (b, v) (List.mem_of_getElem? hget)
      have hmut_v : v.MutLoanLinked D Δ Γ :=
        hwt_v.mutLoanLinked (hD := hwf.declsWf)
      have hborrow_v : v.MutBorrowLinked D Δ Γ Ω :=
        hwf.mutBorrowLinked_of_envRead hread
      have hshared_v : v.SharedBorrowLinked D Δ Γ Ω :=
        hwf.sharedBorrowLinked_of_envRead hread
      have hbindings_tail : Ω.bindings = (pre ++ [(b, v)]) ++ tail := by
        simpa [List.append_assoc] using hbindings
      intro Λ
      exact .cons
        ⟨rfl, fun _ hforget => hforget, .refl rfl, hal_v, hwt_v,
          hmut_v, hborrow_v, hshared_v⟩
        (.refl v) (.refl rfl) (ih (pre ++ [(b, v)]) hbindings_tail _)

/-- Concatenating two retargetings. The loan set threaded through the second one
    is the set accumulated by the first, which is why it is required at every
    loan set. -/
private theorem RetargetedBindings.append {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Λ : Finset LoanId}
    {source target source' target' : List (Binder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target)
    (h' : ∀ Λ' : Finset LoanId,
      RetargetedBindings D Δ Γ Ω Λ' source' target') :
    RetargetedBindings D Δ Γ Ω Λ (source ++ source') (target ++ target') := by
  induction h with
  | nil => exact h' _
  | cons hhead hkeep hsub _ ih => exact .cons hhead hkeep hsub ih

private theorem Env.exists_retargeted_withCurFrame {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r') (hnh : BCEnvHiddenFree Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ out : List (Binder × Value),
      RetargetedBindings D Δ Γ Ω Ω.loanSet
        Ω.bindings (Ω.withCurFrame out).bindings ∧
      Ω.frames = (Ω.withCurFrame out).frames ∧
      (Ω.withCurFrame out).toBC = Ω_r' ∧
      Env.OuterFramesFrozen Γ (Ω.withCurFrame out) ∧
      BindingsHiddenKept Γ (Ω.withCurFrame out).bindings := by
  have hwfH : HiddenWf D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  cases Ω_r' with
  | mk targets =>
      change List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧ BC.Subtype D Δ.toBC Γ ∅ p.2 p'.2)
        (bindingsToBC Ω.curFrame.bindings) targets at hsub
      obtain ⟨out, hout, hto, hkept⟩ :=
        retargetBindingsAux [] Ω.curFrame.bindings
          Ω.afterCurFrame.bindings targets Ω.loanSet hD
          Finset.Subset.rfl
          (by simpa using Ω.bindings_eq_curFrame_append) hinv hsub hall hnh
      refine ⟨out, ?_, ?_, ?_,
        hinv.core.outerFrozen.withCurFrame out, ?_⟩
      · rw [Env.bindings_withCurFrame, Ω.bindings_eq_curFrame_append]
        exact hout.append (retargetBindingsIdAux Ω.curFrame.bindings
          Ω.afterCurFrame.bindings Ω.bindings_eq_curFrame_append hinv)
      · exact (Env.frames_withCurFrame Ω out
          hout.forall₂.length_eq.symm).symm
      · unfold Env.toBC
        rw [Env.curFrame_bindings_withCurFrame]
        exact congrArg BC.Env.mk hto
      · rw [Env.bindings_withCurFrame]
        exact hkept.append (BindingsHiddenKept.of_hiddenWf hwfH fun p hp => by
          rw [Ω.bindings_eq_curFrame_append]
          exact List.mem_append_right _ hp)

private theorem Env.exists_retargeted {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r') (hnh : BCEnvHiddenFree Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω' : Env,
      RetargetedBindings D Δ Γ Ω Ω.loanSet
        Ω.bindings Ω'.bindings ∧
      Ω.frames = Ω'.frames ∧
      Ω'.toBC = Ω_r' ∧
      Env.OuterFramesFrozen Γ Ω' ∧ BindingsHiddenKept Γ Ω'.bindings := by
  obtain ⟨out, hr, hf, ht, ho, hk⟩ :=
    Env.exists_retargeted_withCurFrame hinv hsub hall hnh hD
  exact ⟨Ω.withCurFrame out, hr, hf, ht, ho, hk⟩

/-- The retargeting relates `Ω` and `Ω'` element by element. `EnvSubtypeAux`
    threads the loans of the *targets* produced so far, and `RetargetedBindings`
    accumulates exactly that same set at its `cons`, so the derivation carries
    precisely what the accumulated form demands; the frame shapes must agree for
    a binding to face a binding and a `Frame` a `Frame`. -/
private theorem RetargetedBindings.envSubtypeAux {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} :
    ∀ (el el' : List EnvElem) (Λ : Finset LoanId),
      (Env.mk el).frames = (Env.mk el').frames →
      RetargetedBindings D Δ Γ Ω Λ (Env.mk el).bindings (Env.mk el').bindings →
      EnvSubtypeAux D Δ (.ext Γ) Λ el el' := by
  intro el
  induction el with
  | nil =>
      intro el' Λ hframes _
      cases el' with
      | nil => trivial
      | cons e' rest' =>
          cases e' with
          | frame => simp at hframes
          | binding _ _ => simp at hframes
  | cons e rest ih =>
      intro el' Λ hframes h
      cases e with
      | frame =>
          cases el' with
          | nil => simp at hframes
          | cons e' rest' =>
              cases e' with
              | frame =>
                  rw [Env.frames_cons_frame, Env.frames_cons_frame,
                    List.cons_inj_right] at hframes
                  rw [Env.bindings_cons_frame, Env.bindings_cons_frame] at h
                  exact ih rest' Λ hframes h
              | binding _ _ => simp at hframes
      | binding b v =>
          cases el' with
          | nil => simp at hframes
          | cons e' rest' =>
              cases e' with
              | frame => simp at hframes
              | binding b' v' =>
                  rw [Env.frames_cons_binding, Env.frames_cons_binding,
                    List.cons_inj_right] at hframes
                  rw [Env.bindings_cons_binding,
                    Env.bindings_cons_binding] at h
                  cases h with
                  | cons hhead _ hsub htail =>
                      exact ⟨hhead.1, hsub, ih rest' (Λ ∪ v'.loanSet)
                        hframes htail⟩

/-- A retargeting bundle is an `EnvSubtype`, hence a `Reorg-Subtype` step. -/
theorem RetargetedBindings.envSubtype {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env}
    (hframes : Ω.frames = Ω'.frames)
    (h : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings) :
    EnvSubtype D Δ (.ext Γ) Ω Ω' :=
  RetargetedBindings.envSubtypeAux Ω.elems Ω'.elems Ω.loanSet hframes h

private theorem BindingRetargets.bindingsWf {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {source targets : List (Binder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets) :
    ∀ p ∈ targets, p.2.WellFormed D Δ Γ ∅ := by
  induction h with
  | nil =>
      intro p hp
      simp at hp
  | cons hhead _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · subst p
        exact hhead.2.2.2.2.1
      · exact ih p hp

private theorem BindingRetargets.allValidLifetimes {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {source targets : List (Binder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets) :
    ∀ p ∈ targets, Value.AllValidLifetimes Γ p.2 := by
  induction h with
  | nil =>
      intro p hp
      simp at hp
  | cons hhead _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · subst p
        exact hhead.2.2.2.1
      · exact ih p hp

private theorem BindingRetargets.anonDroppable {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {source targets : List (Binder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets)
    (hdrop : ∀ {b : Binder} {v : Value},
      (b, v) ∈ source → b = .anon →
      Forgettable₀ D Δ (.ext Γ) ∅ false v) :
    ∀ {b : Binder} {v : Value},
      (b, v) ∈ targets → b = .anon →
      Forgettable₀ D Δ (.ext Γ) ∅ false v := by
  induction h with
  | nil =>
      intro b v hmem
      simp at hmem
  | @cons sourceHead targetHead sourceTail targetTail
      hhead htail ih =>
      obtain ⟨sourceBinder, sourceValue⟩ := sourceHead
      obtain ⟨targetBinder, targetValue⟩ := targetHead
      unfold BindingRetargets at hhead
      change sourceBinder = targetBinder ∧ _ at hhead
      intro b v hmem hb
      rcases List.mem_cons.mp hmem with hheadMem | htailMem
      · injection hheadMem with hbinder hvalue
        subst hbinder
        subst hvalue
        have hsourceAnon : sourceBinder = BC.Binder.anon := by
          rw [hhead.1]
          exact hb
        exact hhead.2.1 hsourceAnon
          (hdrop (List.mem_cons_self) hsourceAnon)
      · exact ih
          (fun hmem hAnon =>
            hdrop (List.mem_cons_of_mem _ hmem) hAnon)
          htailMem hb

private theorem BindingRetargets.getElem?_target {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {source targets : List (Binder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets) :
    ∀ {i : Nat} {target : Binder × Value},
      targets[i]? = some target →
      ∃ sourceBinding,
        source[i]? = some sourceBinding ∧
        BindingRetargets D Δ Γ Ω sourceBinding target := by
  induction h with
  | nil =>
      intro i target hget
      simp at hget
  | cons hhead _ ih =>
      intro i target hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst target
          exact ⟨_, rfl, hhead⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨sourceBinding, hsource, hrel⟩ := ih hget
          exact ⟨sourceBinding, by
            simp only [List.getElem?_cons_succ]
            exact hsource, hrel⟩

private theorem BindingRetargets.getElem?_source {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {source targets : List (Binder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets) :
    ∀ {i : Nat} {sourceBinding : Binder × Value},
      source[i]? = some sourceBinding →
      ∃ target,
        targets[i]? = some target ∧
        BindingRetargets D Δ Γ Ω sourceBinding target := by
  induction h with
  | nil =>
      intro i sourceBinding hget
      simp at hget
  | cons hhead _ ih =>
      intro i sourceBinding hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst sourceBinding
          exact ⟨_, rfl, hhead⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨target, htarget, hrel⟩ := ih hget
          exact ⟨target, by
            simp only [List.getElem?_cons_succ]
            exact htarget, hrel⟩

private theorem BindingRetargets.reservedRecordsRel {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings) :
    Env.ReservedRecordsRel D Δ Γ Ω Ω' := by
  have key : ∀ {xs ys : List (Binder × Value)},
      List.Forall₂ (BindingRetargets D Δ Γ Ω) xs ys → ∀ i : Nat,
      Option.Rel (fun v w : Value => List.Forall₂ (ReservedRecord.Rel D Δ Γ)
        v.reservedRecords w.reservedRecords) (xs[i]?.map Prod.snd) (ys[i]?.map Prod.snd) := by
    intro xs ys hs
    induction hs with
    | nil => intro i; simp only [List.getElem?_nil, Option.map_none]; exact .none
    | cons hh ht ih =>
        intro i
        cases i with
        | zero => exact .some hh.2.2.1.reservedRecords
        | succ i => exact ih i
  exact key h

/-- `BindingRetargets.reservedRecordsRel`, the retained contents related by subtyping steps in
    the context of the retargeting. -/
private theorem BindingRetargets.reservedRecordsRelAt {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings) :
    Env.ReservedRecordsRelR (Value.ContentRelAt D Δ (.ext Γ)) D Δ Γ Ω Ω' := by
  have key : ∀ {xs ys : List (Binder × Value)},
      List.Forall₂ (BindingRetargets D Δ Γ Ω) xs ys → ∀ i : Nat,
      Option.Rel (Value.ReservedRecordsR (Value.ContentRelAt D Δ (.ext Γ)) D Δ Γ)
        (xs[i]?.map Prod.snd) (ys[i]?.map Prod.snd) := by
    intro xs ys hs
    induction hs with
    | nil => intro i; simp only [List.getElem?_nil, Option.map_none]; exact .none
    | cons hh ht ih =>
        intro i
        cases i with
        | zero =>
            exact .some (Subtype.reservedRecordsR (fun hs => .single ⟨_, _, hs⟩)
              (fun _ => .refl) (fun h h' => h.trans h') hh.2.2.1)
        | succ i => exact ih i
  exact key h

private theorem BindingRetargets.envRead_mutLoan_target (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ true)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ (π' : Path) (vis' : Bool) (β : Lifetime) (τs' : List BC.Value),
      EnvRead Ω' π' (.mutLoan vis' ℓ α₀ β τ_f τs') ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ (some α) (some β) ∧
      ∃ Α' : BC.LftSet,
        BC.ExtSubtype D Δ.toBC (.ext Γ) Α' .regular (latestFuture τ_f τs)
          (latestFuture τ_f τs') := by
  cases hread with
  | @base source hlook hinner =>
      obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨targetBinding, htargetGet, hrel⟩ :=
        BindingRetargets.getElem?_source h hsourceGet
      have htargetLook :
          Ω'.lookup π.pos = some targetBinding.2 := by
        unfold Env.lookup
        rw [htargetGet]
        rfl
      unfold BindingRetargets at hrel
      rw [hsourceValue] at hrel
      obtain ⟨Q', vis', β, τs', htarget, hbranches, hle, hsub⟩ :=
        hrel.2.2.1.mutLoanTarget hD
          (hsourceValue ▸
            hwfΩ sourceBinding (List.mem_of_getElem? hsourceGet)) hinner
      exact ⟨⟨π.pos, Q'⟩, vis', β, τs',
        EnvRead.base htargetLook htarget, rfl,
        hbranches, hle, hsub⟩

private theorem BindingRetargets.envRead_mutLoan_origin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ true)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {vis' : Bool} {ℓ : LoanId} {α₀ β : Lifetime}
    {τ_f : BC.Value} {τs' : List BC.Value}
    (hread : EnvRead Ω' π (.mutLoan vis' ℓ α₀ β τ_f τs')) :
    ∃ (π₀ : Path) (vis : Bool) (α : Lifetime) (τs : List BC.Value),
      EnvRead Ω π₀ (.mutLoan vis ℓ α₀ α τ_f τs) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ (some α) (some β) ∧
      ∃ Α' : BC.LftSet,
        BC.ExtSubtype D Δ.toBC (.ext Γ) Α' .regular (latestFuture τ_f τs)
          (latestFuture τ_f τs') := by
  cases hread with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, hsourceGet, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      have hsourceLook :
          Ω.lookup π.pos = some sourceBinding.2 := by
        unfold Env.lookup
        rw [hsourceGet]
        rfl
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      obtain ⟨Q₀, vis, α, τs, hsource, hbranches, hle, hsub⟩ :=
        hrel.2.2.1.mutLoanOrigin hD
          (hwfΩ sourceBinding (List.mem_of_getElem? hsourceGet)) hinner
      exact ⟨⟨π.pos, Q₀⟩, vis, α, τs,
        EnvRead.base hsourceLook hsource, rfl,
        hbranches, hle, hsub⟩

private theorem BindingRetargets.envRead_mutBorrow_target (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ true)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (π' : Path) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c) ∧
      π'.pos = π.pos ∧
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftGe Γ α β ∧ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ'_p τ_p ∧
      SubtypeSteps D Δ Γ v_c v'_c := by
  cases hread with
  | @base source hlook hinner =>
      obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨targetBinding, htargetGet, hrel⟩ :=
        BindingRetargets.getElem?_source h hsourceGet
      have htargetLook :
          Ω'.lookup π.pos = some targetBinding.2 := by
        unfold Env.lookup
        rw [htargetGet]
        rfl
      unfold BindingRetargets at hrel
      rw [hsourceValue] at hrel
      obtain ⟨Q', β, τ'_p, v'_c, htarget,
          htrace, hle, hsub, hsteps⟩ :=
        hrel.2.2.1.mutBorrowTarget hD
          (hsourceValue ▸
            hwfΩ sourceBinding (List.mem_of_getElem? hsourceGet)) hinner
      have hbranches :=
        PathElems.branches_eq_of_borrowTrace_eq htrace
      exact ⟨⟨π.pos, Q'⟩, β, τ'_p, v'_c,
        EnvRead.base htargetLook htarget, rfl,
        htrace, hbranches, hle, hsub, hsteps⟩

private theorem BindingRetargets.envRead_mutBorrow_origin {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (π₀ : Path) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Value) (w_c : Value),
      EnvRead Ω π₀ (.mutBorrow ℓ β₀ β τ_p_0 σ_p w_c) ∧
      π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs := by
  cases hread with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, hsourceGet, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      have hsourceLook :
          Ω.lookup π.pos = some sourceBinding.2 := by
        unfold Env.lookup
        rw [hsourceGet]
        rfl
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      obtain ⟨Q₀, β₀, β, σ_p, w_c,
          hsource, htrace⟩ :=
        hrel.2.2.1.mutBorrowOrigin hinner
      have hbranches :=
        PathElems.branches_eq_of_borrowTrace_eq htrace
      exact ⟨⟨π.pos, Q₀⟩, β₀, β, σ_p, w_c,
        EnvRead.base hsourceLook hsource, rfl,
        htrace, hbranches⟩

private theorem BindingRetargets.envRead_sharedLoan_origin_or_fresh {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v_inner : Value}
    (hread : EnvRead Ω' π (.shrLoan vis ℓ α v_inner)) :
    (∃ (π₀ : Path) (vis₀ : Bool) (β : Option Lifetime) (w_inner : Value),
      EnvRead Ω π₀ (.shrLoan vis₀ ℓ β w_inner) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs) ∨
    ℓ ∉ Ω.loanSet := by
  cases hread with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, hsourceGet, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      have hsourceLook :
          Ω.lookup π.pos = some sourceBinding.2 := by
        unfold Env.lookup
        rw [hsourceGet]
        rfl
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      rcases hrel.2.2.1.sharedLoanOriginOrFresh hinner with
        ⟨Q₀, vis₀, β, w_inner, hsource, hbranches⟩ | hfresh
      · exact Or.inl ⟨⟨π.pos, Q₀⟩, vis₀, β, w_inner,
          EnvRead.base hsourceLook hsource, rfl, hbranches⟩
      · exact Or.inr hfresh

private theorem BindingRetargets.envRead_sharedBorrow_origin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ true)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value}
    (hread : EnvRead Ω' π
      (.shrBorrow ℓ α₀ τ₀ β τ')) :
    ∃ (π₀ : Path) (α : Option Lifetime) (τ : BC.Value),
      EnvRead Ω π₀ (.shrBorrow ℓ α₀ τ₀ α τ) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ β α ∧
      SharedViewSteps D Δ Γ τ τ' := by
  cases hread with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, hsourceGet, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      have hsourceLook :
          Ω.lookup π.pos = some sourceBinding.2 := by
        unfold Env.lookup
        rw [hsourceGet]
        rfl
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      obtain ⟨Q₀, α, τ, hsource, hbranches,
          hle, hsub⟩ :=
        hrel.2.2.1.sharedBorrowOrigin hD
          (hwfΩ sourceBinding (List.mem_of_getElem? hsourceGet)) hinner
      exact ⟨⟨π.pos, Q₀⟩, α, τ,
        EnvRead.base hsourceLook hsource, rfl,
        hbranches, hle, hsub⟩

private theorem RetargetedBindings.envRead_sharedLoan_target {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId}
    (h : RetargetedBindings D Δ Γ Ω Λ
      Ω.bindings Ω'.bindings)
    {π : Path} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value}
    (hread : EnvRead Ω π (.shrLoan vis ℓ α v_inner))
    (husable : UsableSharedLifetime Γ α) :
    ∃ (π' : Path) (vis' : Bool) (β : Option Lifetime)
      (v'_inner : Value),
      EnvRead Ω' π' (.shrLoan vis' ℓ β v'_inner) ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ α β ∧
      SubtypeSteps D Δ Γ v_inner v'_inner := by
  cases hread with
  | @base source hlook hinner =>
      obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨targetBinding, Λ', htargetGet,
          hrel, hsub⟩ :=
        h.getElem?_source hsourceGet
      have htargetLook :
          Ω'.lookup π.pos = some targetBinding.2 := by
        unfold Env.lookup
        rw [htargetGet]
        rfl
      rw [hsourceValue] at hsub
      obtain ⟨Q', vis', β, v'_inner, htarget,
          hbranches, hle, hsteps⟩ :=
        hsub.sharedLoanTargets.read hinner husable
      exact ⟨⟨π.pos, Q'⟩, vis', β, v'_inner,
        EnvRead.base htargetLook htarget, rfl,
        hbranches, hle, hsteps⟩

/-- A bottom holding a value read in a retargeted environment has an image, a bottom holding
    a value reached by subtyping steps, in the same binding (`Subtype.botTargets`). -/
private theorem RetargetedBindings.envRead_bot_target {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId}
    (h : RetargetedBindings D Δ Γ Ω Λ Ω.bindings Ω'.bindings)
    {π : Path} {v₀ : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v₀) τ)) :
    ∃ (π' : Path) (v'₀ : Value) (τ' : BC.Value),
      EnvRead Ω' π' (.bot (some v'₀) τ') ∧ SubtypeSteps D Δ Γ v₀ v'₀ := by
  cases hread with
  | @base source hlook hinner =>
      obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨targetBinding, Λ', htargetGet, hrel, hsub⟩ :=
        h.getElem?_source hsourceGet
      have htargetLook : Ω'.lookup π.pos = some targetBinding.2 := by
        unfold Env.lookup
        rw [htargetGet]
        rfl
      rw [hsourceValue] at hsub
      obtain ⟨Q', v'₀, τ', htarget, hsteps⟩ := hsub.botTargets.read hinner
      exact ⟨⟨π.pos, Q'⟩, v'₀, τ', EnvRead.base htargetLook htarget,
        SubtypeSteps.of_reflTransGen hsteps⟩

/-! ### Transporting the cyclic loan/borrow pair

`Subtype-CyclicMutableLoan` preserves the loan identifier and the base future
type, `Subtype-CyclicMutableBorrow` preserves the loan identifier and the
retained value, so the payloads of `Env.WellFormed.{cmlToCmb,cmbToCml}` cross a
retargeting step unchanged (`Subtype.cyclicLinks`). -/

private theorem BindingRetargets.envRead_cyclicMutLoan_target {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π' : Path) (vis' : Bool) (β : Option Lifetime)
      (τs' : List BC.Value),
      EnvRead Ω' π' (.cyclicMutLoan vis' ℓ Α_c β τ_f τs') ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs = PathElems.branches π.projs := by
  cases hread with
  | @base source hlook hinner =>
      obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨targetBinding, htargetGet, hrel⟩ :=
        BindingRetargets.getElem?_source h hsourceGet
      have htargetLook :
          Ω'.lookup π.pos = some targetBinding.2 := by
        unfold Env.lookup
        rw [htargetGet]
        rfl
      unfold BindingRetargets at hrel
      rw [hsourceValue] at hrel
      obtain ⟨Q', vis', β, τs', htarget, hbranches⟩ :=
        hrel.2.2.1.cyclicLinks.loanTarget hinner
      exact ⟨⟨π.pos, Q'⟩, vis', β, τs',
        EnvRead.base htargetLook htarget, rfl, hbranches⟩

private theorem BindingRetargets.envRead_cyclicMutLoan_origin {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω' π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π₀ : Path) (vis₀ : Bool) (β : Option Lifetime)
      (τs₀ : List BC.Value),
      EnvRead Ω π₀ (.cyclicMutLoan vis₀ ℓ Α_c β τ_f τs₀) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs = PathElems.branches π.projs := by
  cases hread with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, hsourceGet, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      have hsourceLook :
          Ω.lookup π.pos = some sourceBinding.2 := by
        unfold Env.lookup
        rw [hsourceGet]
        rfl
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      obtain ⟨Q₀, vis₀, β, τs₀, hsource, hbranches⟩ :=
        hrel.2.2.1.cyclicLinks.loanOrigin hinner
      exact ⟨⟨π.pos, Q₀⟩, vis₀, β, τs₀,
        EnvRead.base hsourceLook hsource, rfl, hbranches⟩

private theorem BindingRetargets.envRead_cyclicMutBorrow_target {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (π' : Path) (β : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value) (v'_c : Value),
      EnvRead Ω' π' (.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧
      v_c.ContentRel D Δ v'_c ∧
      π'.pos = π.pos ∧
      PathElems.borrowTrace π'.projs = PathElems.borrowTrace π.projs ∧
      PathElems.branches π'.projs = PathElems.branches π.projs := by
  cases hread with
  | @base source hlook hinner =>
      obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨targetBinding, htargetGet, hrel⟩ :=
        BindingRetargets.getElem?_source h hsourceGet
      have htargetLook :
          Ω'.lookup π.pos = some targetBinding.2 := by
        unfold Env.lookup
        rw [htargetGet]
        rfl
      unfold BindingRetargets at hrel
      rw [hsourceValue] at hrel
      obtain ⟨Q', β, τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, htarget, hc, htrace⟩ :=
        hrel.2.2.1.cyclicLinks.borrowTarget hinner
      exact ⟨⟨π.pos, Q'⟩, β, τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c,
        EnvRead.base htargetLook htarget, hc, rfl, htrace,
        PathElems.branches_eq_of_borrowTrace_eq htrace⟩

/-- `BindingRetargets.envRead_cyclicMutBorrow_target`, the retained contents related by subtyping
    steps in the context of the retargeting. -/
private theorem BindingRetargets.envRead_cyclicMutBorrow_targetAt {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (π' : Path) (β : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value) (v'_c : Value),
      EnvRead Ω' π' (.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧
      Value.ContentRelAt D Δ (.ext Γ) v_c v'_c ∧
      π'.pos = π.pos ∧
      PathElems.borrowTrace π'.projs = PathElems.borrowTrace π.projs ∧
      PathElems.branches π'.projs = PathElems.branches π.projs := by
  cases hread with
  | @base source hlook hinner =>
      obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨targetBinding, htargetGet, hrel⟩ :=
        BindingRetargets.getElem?_source h hsourceGet
      have htargetLook :
          Ω'.lookup π.pos = some targetBinding.2 := by
        unfold Env.lookup
        rw [htargetGet]
        rfl
      unfold BindingRetargets at hrel
      rw [hsourceValue] at hrel
      obtain ⟨Q', β, τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, htarget, hc, htrace⟩ :=
        hrel.2.2.1.cyclicLinksAt.borrowTarget hinner
      exact ⟨⟨π.pos, Q'⟩, β, τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c,
        EnvRead.base htargetLook htarget, hc, rfl, htrace,
        PathElems.branches_eq_of_borrowTrace_eq htrace⟩

private theorem BindingRetargets.envRead_cyclicMutBorrow_origin {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hread : EnvRead Ω' π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (π₀ : Path) (β : Option Lifetime) (τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c : BC.Value) (v₀_c : Value),
      EnvRead Ω π₀ (.cyclicMutBorrow ℓ Α_c β τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c v₀_c) ∧
      v₀_c.ContentRel D Δ v_c ∧
      π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs ∧
      PathElems.branches π₀.projs = PathElems.branches π.projs := by
  cases hread with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, hsourceGet, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      have hsourceLook :
          Ω.lookup π.pos = some sourceBinding.2 := by
        unfold Env.lookup
        rw [hsourceGet]
        rfl
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      obtain ⟨Q₀, β, τ₀_p_0, τ₀_p, τ₀_c_0, τ₀_c, v₀_c, hsource, hc, htrace⟩ :=
        hrel.2.2.1.cyclicLinks.borrowOrigin hinner
      exact ⟨⟨π.pos, Q₀⟩, β, τ₀_p_0, τ₀_p, τ₀_c_0, τ₀_c, v₀_c,
        EnvRead.base hsourceLook hsource, hc, rfl, htrace,
        PathElems.branches_eq_of_borrowTrace_eq htrace⟩

private theorem PlaceEval.retargetEnv {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hbindings : RetargetedBindings D Δ Γ Ω Λ
      Ω.bindings Ω'.bindings)
    {π π_out ρ : Path} {v out : Value}
    {P : Projs} {capa : Capa}
    (hpe : PlaceEval Γ Ω π v P capa out π_out)
    (hroot : EnvRead Ω ρ v)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (pre' : Path) :
    ∃ out' π',
      PlaceEval Γ Ω' pre' v P capa out' π' ∧
      SubtypeSteps D Δ Γ out out' := by
  induction hpe generalizing ρ pre' with
  | ifThenElse hv hi ih =>
      subst hv
      obtain ⟨out', π', he, ht⟩ := ih
        (hroot.append (.ifThenElse rfl rfl (.base rfl rfl)))
        hcap (pre' ++ [PathElem.ifThenElse])
      exact ⟨out', π', .ifThenElse rfl he, ht⟩
  | enterReservedLoan hv hk hi ih =>
      subst hv
      obtain ⟨out', π', he, ht⟩ := ih
        (hroot.append (.resLoan rfl rfl (.base rfl rfl))) hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π', .enterReservedLoan rfl hk he, ht⟩
  | enterActivatedResLoan hv hi ih =>
      subst hv
      obtain ⟨out', π', he, ht⟩ := ih
        (hroot.append (.activatedResLoan rfl rfl (.base rfl rfl))) hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π', .enterActivatedResLoan rfl he, ht⟩
  | enterGhost hv hi ih =>
      subst hv
      obtain ⟨out', π', he, ht⟩ := ih
        (hroot.append (.ghost rfl rfl (.base rfl rfl))) hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π', .enterGhost rfl he, ht⟩
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      obtain ⟨out', π', he, ht⟩ := ih
        (hroot.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π', .enterActivatedResBorrow rfl he, ht⟩
  | cyclicResBorrow _ _ _ _ _ _ =>
      -- TODO(exadt-w3): the jump lands at the retargeted cyclic reserved loan, whose content
      -- `c₁` is the subtyped content (`ContentSteps c c₁`, Subtype-CyclicReservedLoan), so the
      -- evaluation continues in `c₁`, not in `c` where the induction hypothesis evaluates:
      -- needs place evaluation transported along content subtyping steps.
      sorry
  | base hP hout =>
      exact ⟨_, pre', .base hP hout, .refl⟩
  | derefBox hv hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefBox rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.deref])
      exact ⟨out', π', .derefBox rfl hP hpe', hsteps⟩
  | derefMutBorrow hv hP hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.deref])
      exact ⟨out', π',
        .derefMutBorrow rfl hP hallow hpe', hsteps⟩
  | derefMutBorrowDerefCapa hv hP hk hle hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.deref])
      exact ⟨out', π',
        .derefMutBorrowDerefCapa rfl hP hk hle hpe',
        hsteps⟩
  | @derefShrBorrow π π_out π_inner v v_l out
      ℓ α₀ τ₀ α β τ visL P' capa
      hv hloan hallow hinner ih =>
      subst hv
      obtain ⟨π_l₀, vis₀, β₀, v_l₀, hloan₀, hα₀β₀, -⟩ :=
        hwf.sbToSl hroot
      have hloan₀' : EnvRead Ω π_l₀
          (.shrLoan vis₀ ℓ β₀ v_l₀) := by
        simpa [Env.consAnonList] using hloan₀
      have hloan' : EnvRead (Env.consAnonList [] Ω) π_out
          (.shrLoan visL ℓ β v_l) := by
        simpa [Env.consAnonList] using hloan
      have hpath : π_l₀ = π_out :=
        (hwf.slUnique (π := π_l₀)
          (π' := π_out) hloan₀ hloan').symm
      subst π_out
      have hloanValue := EnvRead.det hloan₀' hloan
      injection hloanValue with hβ hvl
      subst β
      subst v_l
      have hall := hwf.allLive_of_envRead hroot
      have husable : UsableSharedLifetime Γ β₀ :=
        ⟨α₀, hall.1, hα₀β₀⟩
      obtain ⟨π_l', visL', γ, v_l', hloan', hpos,
          hbranches, hβγ, hloanSteps⟩ :=
        hbindings.envRead_sharedLoan_target
          hloan₀ husable
      have hrootLoan := hloan₀'.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨mid, π_mid, hmid, hsteps₀⟩ :=
        ih hrootLoan hcap
          (π_l' ++ [PathElem.loan])
      obtain ⟨out', π', hout, hsteps₁⟩ :=
        hloanSteps.placeEval_sameEnv hmid hcap
          (π_l' ++ [PathElem.loan])
      exact ⟨out', π',
        .derefShrBorrow rfl hloan' hallow hout,
        .trans hsteps₀ hsteps₁⟩
  | enterSharedLoan hv hk hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π',
        .enterSharedLoan rfl hk hpe', hsteps⟩
  | enterVirtualMutLoan hv hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π',
        .enterVirtualMutLoan rfl hallow hpe', hsteps⟩
  | enterFakeMutLoan hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π',
        .enterFakeMutLoan rfl hpe', hsteps⟩
  | cyclicMutLoan _ _ _ _ =>
      /- `PlaceProj-CyclicMutableLoan` jumps to the matching cyclic mutable
         borrow and continues in its retained value, discarding the incoming
         path exactly as `derefShrBorrow` does. Retargeting keeps the loan
         identifier, but Subtype-CyclicMutableBorrow subtypes the retained value. -/
      -- TODO(exadt-w3): the jump lands at the retargeted borrow, whose content `v'_c` is the
      -- subtyped content (`ContentRel v_c v'_c`), so the evaluation continues in `v'_c`, not
      -- in `v_c` where the induction hypothesis evaluates: needs place evaluation transported
      -- along content subtyping steps.
      sorry
  | enterVirtualBottom hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.bot])
      exact ⟨out', π',
        .enterVirtualBottom rfl hpe', hsteps⟩
  | @fieldTuple π₀ π₁ source component out vs index
      P₀ Q capa hv hlookup hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.field _])
      exact ⟨out', π',
        .fieldTuple rfl hlookup hP hpe', hsteps⟩

  | fieldAdt hv hlookup hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.field _])
      exact ⟨out', π',
        .fieldAdt rfl hlookup hP hpe', hsteps⟩

private theorem PlaceEval.retarget_shared {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {Λ₀ Λ : Finset LoanId}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hbindings : RetargetedBindings D Δ Γ Ω Λ₀
      Ω.bindings Ω'.bindings)
    {π π_out ρ : Path} {v v' out : Value}
    {P : Projs} {capa : Capa}
    (hpe : PlaceEval Γ Ω π v P capa out π_out)
    (hroot : EnvRead Ω ρ v)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (hsub : Subtype D Δ (.ext Γ) ∅ Λ v v')
    (pre' : Path) :
    ∃ out' π',
      PlaceEval Γ Ω' pre' v' P capa out' π' ∧
      SubtypeSteps D Δ Γ out out' := by
  obtain ⟨mid, π_mid, hmid, hsteps₀⟩ :=
    hpe.retargetEnv hwf hbindings hroot hcap pre'
  obtain ⟨out', π', hout, hsteps₁⟩ :=
    hsub.placeEval_sameEnv hmid hcap pre'
  exact ⟨out', π', hout,
    .trans hsteps₀ hsteps₁⟩

/-- Subtyping steps in a fixed context keep the segments ending at a key. -/
private theorem Value.ContentRelAt.segTargets {Δ : TyVarCtx} {Γx : BC.ExtLftCtx} {a b : Value}
    (ℓk : LoanId) (h : Value.ContentRelAt D Δ Γx a b) : Value.SegTargets Γx.ctx ℓk a b := by
  induction h with
  | refl => exact Value.SegTargets.refl
  | tail _ hs ih =>
      obtain ⟨Α, Λ, hs⟩ := hs
      exact ih.trans (hs.segTargets ℓk)

private theorem SubtypeSteps.segTargets {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (ℓk : LoanId) (h : SubtypeSteps D Δ Γ a b) :
    Value.SegTargets (BC.ExtLftCtx.ext Γ).ctx ℓk a b := by
  induction h with
  | refl => exact Value.SegTargets.refl
  | step hs => exact hs.segTargets ℓk
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁

/-- **The positional bounds along a retargeting.** The bounding shared loan, of a lifetime above
    a live lifetime, is retargeted to a shared loan of `Ω'` of a larger lifetime `x`; the logical
    read from it to our loan transports segment by segment (`Value.SegTargets`, the jumps through
    the retargeted cyclic pairs in the same context), and ends at a shared loan with our loan's
    identifier, which is the image of our loan by uniqueness. -/
private theorem RetargetedBindings.boundAtLoan {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {Λ : Finset LoanId} (hbindings : RetargetedBindings D Δ Γ Ω Λ Ω.bindings Ω'.bindings)
    (hslUnique : ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {α α' : Option Lifetime} {v v' : Value},
      EnvRead Ω' π (.shrLoan vis ℓ α v) →
      EnvRead Ω' π' (.shrLoan vis' ℓ α' v') → π' = π)
    {α₀ : Lifetime} (hα₀ : BC.LftLive Γ α₀) {U : List (Option Lifetime)}
    (hαU : ∀ u ∈ U, BC.LftLe Γ (some α₀) u)
    {vis vis' : Bool} {ℓ : LoanId} {β γ : Option Lifetime} {v_l v_l' : Value} {π_l' : Path}
    (hβ : BC.LftLe Γ (some α₀) β)
    (hloan' : EnvRead Ω' π_l' (.shrLoan vis' ℓ γ v_l'))
    (hU : Value.BoundAtLoan Ω U (.shrLoan vis ℓ β v_l)) :
    ∃ x u₀, u₀ ∈ U ∧ BC.LftLe Γ u₀ x ∧
      Value.BoundAtLoan Ω' (x :: U) (.shrLoan vis' ℓ γ v_l') := by
  have hpointwise := hbindings.forall₂
  obtain ⟨π_o, vis_o, ℓ_o, ρ_o, w, hro, hρo, hlog⟩ := hU
  obtain ⟨π_o', vis_o', x, w', hro', -, -, hρx, hsteps_o⟩ :=
    hbindings.envRead_sharedLoan_target hro ⟨α₀, hα₀, hαU ρ_o hρo⟩
  refine ⟨x, ρ_o, hρo, hρx, π_o', vis_o', ℓ_o, x, w', hro', List.mem_cons_self, ?_⟩
  intro Γ'' ρ hρ
  have hρU : ∀ u ∈ U, BC.LftLe Γ'' (some ρ) u := fun u hu => hρ u (List.mem_cons_of_mem _ hu)
  have hfin : ∀ {vis₁ : Bool} {α₁ : Option Lifetime} {c₁ : Value},
      HiddenLogicalRead Γ'' Ω' ρ (.shrLoan vis_o' ℓ_o x w') (.shrLoan vis₁ ℓ α₁ c₁) →
      HiddenLogicalRead Γ'' Ω' ρ (.shrLoan vis_o' ℓ_o x w') (.shrLoan vis' ℓ γ v_l') := by
    intro vis₁ α₁ c₁ hy
    obtain ⟨π', hπ'⟩ := hy.envRead hro'
    have hπ : π' = π_l' := hslUnique hloan' hπ'
    subst hπ
    rw [EnvRead.det hπ' hloan'] at hy
    exact hy
  rcases (hlog Γ'' ρ hρU).of_shrLoan with heq | hlog'
  · cases heq
    exact hfin (.read (Read.base rfl rfl) ShcPath.nil)
  · have hnd : ¬ BC.LftDead (BC.ExtLftCtx.ext Γ).ctx β := fun hd =>
      BC.LftDead.some_iff.mp (hd.leDead hβ) hα₀
    obtain ⟨y, hy, hky⟩ := hlog'.transportE id (Value.SegTargets (BC.ExtLftCtx.ext Γ).ctx ℓ)
      (Value.SegKey (BC.ExtLftCtx.ext Γ).ctx ℓ)
      (fun w => Value.SegKey (BC.ExtLftCtx.ext Γ).ctx ℓ w w)
      (fun _ h => h)
      (fun {v v' w P} hR hr hP hE => by
        obtain ⟨P', w', hr', hk', hc⟩ := hR.read hr hE
        exact ⟨P', w', hr', hc Γ'' ρ hP, hk'⟩)
      (fun {vis ℓ Α α τ_f τs w'} hR => by
        obtain ⟨vis', Α', α', τ_f', τs', rfl⟩ := hR
        exact ⟨vis', Α', α', τ_f', τs', rfl⟩)
      (fun {π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c} hb => by
        obtain ⟨π', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hb', hc, -⟩ :=
          BindingRetargets.envRead_cyclicMutBorrow_targetAt hpointwise hb
        exact ⟨π', _, β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hb', hc.segTargets _⟩)
      (fun {ℓ Α β₀ β τ_f_0 τ_f τ_p τs w'} hR => by
        obtain ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩ := hR
        exact ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩)
      (fun {π vis ℓ Α β₀ β τ_f τs v_c} hl => by
        obtain ⟨π', vis₁, β₁, ts₁, c₁, hl', hcs, -, -⟩ :=
          (BindingRetargets.reservedRecordsRelAt hpointwise).cyclicResLoan_target hl
        exact ⟨π', vis₁, _, β₁, _, ts₁, c₁, hl', hcs.segTargets _⟩)
      ⟨_, _, _, _, _, rfl⟩ ⟨_, _, _, _, _, _, rfl⟩
      ⟨rfl, hnd, _, _, _, rfl, BC.LftLe.refl rfl⟩ (hsteps_o.segTargets ℓ)
    obtain ⟨-, -, vis₁, α₁, c₁, rfl, -⟩ := hky
    exact hfin (HiddenLogicalRead.step (e := .loan) rfl
      (fun _ _ _ _ _ _ _ _ he _ => by cases he) (fun _ _ _ _ _ _ _ _ _ hv => by cases hv)
      (fun _ _ _ _ _ _ he _ => by cases he)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv) hy)

private theorem RetargetedBindings.sbToSl (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hbindings : RetargetedBindings D Δ Γ Ω Λ
      Ω.bindings Ω'.bindings)
    (hslUnique : ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {α α' : Option Lifetime} {v v' : Value},
      EnvRead Ω' π (.shrLoan vis ℓ α v) →
      EnvRead Ω' π' (.shrLoan vis' ℓ α' v') → π' = π) :
    ∀ {π_b' : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α' : Option Lifetime} {τ' : BC.Value},
      EnvRead Ω' π_b'
        (.shrBorrow ℓ α₀ τ₀ α' τ') →
      ∃ (π_l' : Path) (vis' : Bool) (β' : Option Lifetime)
        (v_l' : Value),
        EnvRead Ω' π_l' (.shrLoan vis' ℓ β' v_l') ∧
        BC.LftLe Γ (some α₀) β' ∧
        ∃ U : List (Option Lifetime), (∀ u ∈ U, BC.LftLe Γ (some α₀) u) ∧
          Value.BoundAtLoan Ω' U (.shrLoan vis' ℓ β' v_l') ∧
          SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v_l' τ₀ := by
  intro π_b' ℓ α₀ τ₀ α' τ' hborrow'
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  obtain ⟨π_b, α, τ, hborrow, hposBorrow,
      hbranchesBorrow, hα'α, hττ'⟩ :=
    BindingRetargets.envRead_sharedBorrow_origin hD (fun p hp => (hwf.bindingsWf p hp).to_allowDead)
      hpointwise hborrow'
  obtain ⟨π_l, visL, β, v_l, hloan, hα₀β, U, hαU, hU, hshared⟩ :=
    hwf.sbToSl hborrow
  have hallBorrow := hwf.allLive_of_envRead hborrow
  have husable : UsableSharedLifetime Γ β :=
    ⟨α₀, hallBorrow.1, hα₀β⟩
  obtain ⟨π_l', visL', γ, v_l', hloan', hposLoan,
      hbranchesLoan, hβγ, hloanSteps⟩ :=
    hbindings.envRead_sharedLoan_target
      hloan husable
  have hrootLoan := hloan.append
    (Read.shrLoan rfl rfl (Read.base rfl rfl))
  have hwf_l := hwf.wellTyped_of_envRead hrootLoan
  have hshared' : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v_l' τ₀ :=
    hshared.subtypeSteps hloanSteps hwf.declsWf hwf_l hαU hU.toBoundAt.boundsVisible
  obtain ⟨x, u₀, hu₀, hx, hU'⟩ :=
    hbindings.boundAtLoan hslUnique hallBorrow.1 hαU hα₀β hloan' hU
  exact ⟨π_l', visL', γ, v_l', hloan', .trans hα₀β hβγ, x :: U,
    lftLe_bounds_cons hαU hu₀ hx,
    hU', hshared'.addBound hu₀ hx⟩

private theorem BindingRetargets.mlToMbData (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_l' : Path} {vis' : Bool} {ℓ : LoanId} {α_l₀ α_l' : Lifetime}
    {τ_f : BC.Value} {τs' : List BC.Value}
    (hloan' : EnvRead Ω' π_l'
      (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs')) :
    ∃ (π_b' : Path) (α_b₀ : Lifetime)
      (α_b' : Option Lifetime) (τ_p_0' τ_p' : BC.Value)
      (v_c' : Value),
      EnvRead Ω' π_b'
        (.mutBorrow ℓ α_b₀ α_b' τ_p_0' τ_p' v_c') ∧
      relatedMutb D Δ Γ α_l₀ α_b₀
        τ_f τ_p' := by
  obtain ⟨π_l, vis, α_l, τs, hloan, hposLoan,
      hbranchesLoan, _, _⟩ :=
    BindingRetargets.envRead_mutLoan_origin hD (fun p hp => (hwf.bindingsWf p hp).to_allowDead) h hloan'
  obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_c,
      hborrow, hrelated⟩ :=
    hwf.mlToMb hloan
  obtain ⟨π_b', α_b', τ_p', v_c',
      hborrow', hposBorrow, _, hbranchesBorrow, _,
      hpromise, _⟩ :=
    BindingRetargets.envRead_mutBorrow_target hD (fun p hp => (hwf.bindingsWf p hp).to_allowDead) h hborrow
  exact ⟨π_b', α_b₀, α_b', τ_p_0, τ_p', v_c', hborrow',
    hrelated.1,
    BC.ExtSubtype.trans_ext
      hpromise hrelated.2⟩

private theorem BindingRetargets.mbToMlData (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_b' : Path} {ℓ : LoanId} {α_b₀ : Lifetime}
    {α_b' : Option Lifetime} {τ_p_0' τ_p' : BC.Value} {v_c' : Value}
    (hborrow' : EnvRead Ω' π_b'
      (.mutBorrow ℓ α_b₀ α_b' τ_p_0' τ_p' v_c')) :
    ∃ (π_l' : Path) (vis' : Bool) (α_l₀ α_l' : Lifetime)
      (τ_f : BC.Value) (τs' : List BC.Value),
      EnvRead Ω' π_l'
        (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs') ∧
      relatedMutb D Δ Γ α_l₀ α_b₀
        τ_f τ_p' := by
  cases hborrow' with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, _, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      obtain ⟨π_l, vis_l, α_l₀, α_l, τ_f, τs,
          hloan, hrelated⟩ :=
        hrel.2.2.2.2.2.2.1 hinner
      obtain ⟨π_l', vis_l', α_l', τs', hloan',
          hposLoan, hbranchesLoan, _, _⟩ :=
        BindingRetargets.envRead_mutLoan_target hD (fun p hp => (hwf.bindingsWf p hp).to_allowDead) h hloan
      exact ⟨π_l', vis_l', α_l₀, α_l', τ_f, τs', hloan',
        hrelated⟩

private theorem BindingRetargets.mlUnique (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings) :
    ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      EnvRead Ω' π (.mutLoan vis ℓ α₀ α τ_f τs) →
      EnvRead Ω' π' (.mutLoan vis' ℓ α'₀ α' τ'_f τs') →
      π' = π := by
  intro π π' vis vis' ℓ α₀ α α'₀ α' τ_f τ'_f τs τs'
    hread hread'
  obtain ⟨π₀, vis₀, β, σs, hsource, hpos,
      hbranches, _, _⟩ :=
    BindingRetargets.envRead_mutLoan_origin hD (fun p hp => (hwf.bindingsWf p hp).to_allowDead) h hread
  obtain ⟨π₁, vis₁, β', σs', hsource', hpos',
      hbranches', _, _⟩ :=
    BindingRetargets.envRead_mutLoan_origin hD (fun p hp => (hwf.bindingsWf p hp).to_allowDead) h hread'
  have hsourceEq : π₁ = π₀ :=
    hwf.mlUnique hsource hsource'
  have htargetPos : π.pos = π'.pos := by
    rw [← hpos, ← hpos']
    exact congrArg Path.pos hsourceEq |>.symm
  have htargetBranches :
      PathElems.branches π.projs =
        PathElems.branches π'.projs := by
    rw [← hbranches, ← hbranches']
    exact congrArg
      (fun path => PathElems.branches path.projs)
      hsourceEq |>.symm
  exact EnvRead.mutLoan_paths_eq_of_branches
    hread hread' htargetPos htargetBranches

private theorem BindingRetargets.mbUnique {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings) :
    ∀ {π π' : Path} {ℓ : LoanId}
      {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Value} {v v' : Value},
      EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
      EnvRead Ω' π' (.mutBorrow ℓ α'₀ α' τ'_p_0 τ'_p v') →
      π' = π := by
  intro π π' ℓ α₀ α'₀ α α' τ_p_0 τ'_p_0 τ_p τ'_p v v'
    hread hread'
  obtain ⟨π₀, β₀, β, σ_p, w, hsource, hpos,
      htrace, hbranches⟩ :=
    BindingRetargets.envRead_mutBorrow_origin h hread
  obtain ⟨π₁, β'₀, β', σ'_p, w', hsource', hpos',
      htrace', hbranches'⟩ :=
    BindingRetargets.envRead_mutBorrow_origin h hread'
  have hsourceEq : π₁ = π₀ :=
    hwf.mbUnique hsource hsource'
  have htargetPos : π.pos = π'.pos := by
    rw [← hpos, ← hpos']
    exact congrArg Path.pos hsourceEq |>.symm
  have htargetTrace :
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs := by
    calc
      PathElems.borrowTrace π'.projs =
          PathElems.borrowTrace π₁.projs := htrace'.symm
      _ = PathElems.borrowTrace π₀.projs :=
        congrArg
          (fun path => PathElems.borrowTrace path.projs)
          hsourceEq
      _ = PathElems.borrowTrace π.projs := htrace
  exact EnvRead.mutBorrow_paths_eq_of_trace
    hread hread' htargetPos htargetTrace

private theorem BindingRetargets.envRead_mutBorrow_origin_steps (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω' π
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (π₀ : Path) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Value) (w_c : Value),
      EnvRead Ω π₀ (.mutBorrow ℓ β₀ β τ_p_0 σ_p w_c) ∧
      π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      SubtypeSteps D Δ Γ w_c v_c := by
  obtain ⟨π₀, β₀, β, σ_p, w_c, hsource,
      hpos, htrace, hbranches⟩ :=
    BindingRetargets.envRead_mutBorrow_origin h hread
  obtain ⟨π₁, γ, τ'_p, w'_c, htarget,
      hposTarget, htraceTarget, hbranchesTarget,
      hle, hpromise, hsteps⟩ :=
    BindingRetargets.envRead_mutBorrow_target hD (fun p hp => (hwf.bindingsWf p hp).to_allowDead) h hsource
  have hpath : π = π₁ :=
    BindingRetargets.mbUnique hwf h htarget hread
  subst π
  have hvalue := EnvRead.det htarget hread
  injection hvalue with hℓ hα₀ hα hτp hcurrent
  subst w'_c
  exact ⟨π₀, β₀, β, σ_p, w_c, hsource,
    hpos, htrace, hbranches, hsteps⟩

/-! ### The merged UNICITY fields, and the cyclic pair

`Env.WellFormed`'s UNICITY fields `loanUnique` and `borrowUnique` range over
arbitrary values through `Value.loanId` / `Value.mutBorrowId` rather than over
one loan or borrow kind at a time. Each is discharged by pulling both reads
back to the source environment, applying the source field there, and pushing
the resulting path equality forward with the per-kind `paths_eq` lemmas above; a
*mixed* pair is refuted because the two source reads then sit at the same
path. -/

/-- Which loan family a value belongs to, or `0`. Used only to
    refute the *mixed* alternatives of the merged UNICITY fields. -/
private def Value.loanKindIdx : Value → Nat
  | .mutLoan .. => 1
  | .cyclicMutLoan .. => 2
  | .shrLoan .. => 3
  | .resLoan .. => 4
  | .cyclicResLoan .. => 5
  | _ => 0

private def Value.borrowKindIdx : Value → Nat
  | .mutBorrow .. => 1
  | .cyclicMutBorrow .. => 2
  | .resBorrow .. => 3
  | .cyclicResBorrow .. => 4
  | _ => 0

private theorem Value.loanKindIdx_eq_three {v : Value}
    (h : v.loanKindIdx = 3) :
    ∃ (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (w : Value),
      v = .shrLoan vis ℓ α w := by
  cases v with
  | resLoan | resBorrow | activatedResLoan | ghost | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.loanKindIdx] at h
  | shrLoan vis ℓ α w => exact ⟨vis, ℓ, α, w, rfl⟩
  | lit | var | tuple | box | mutLoan | mutBorrow | deadMutBorrow
      | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
      | shrBorrow | deadShrBorrow | adt | bot | ifThenElse | fnPtr =>
          simp [Value.loanKindIdx] at h

private theorem envRead_loanId_mem {Ω : Env} {π : Path} {v : Value}
    {ℓ : LoanId} (hread : EnvRead Ω π v) (hid : v.loanId = some ℓ) :
    ℓ ∈ Ω.loanSet := by
  refine hread.loanSet_subset ?_
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, Α_c, α, τ_f, τs, rfl⟩ | ⟨vis, α, w, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

/-- Pull a target read carrying a loan identifier back to a source read of the
    same kind carrying the same identifier. Only a *shared* loan may be absent
    from the source (`Subtype-SharedLoan-Right` invents one). -/
private theorem BindingRetargets.loanPullback (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {v : Value}
    (hread : EnvRead Ω' π v) (hid : v.loanId = some ℓ) :
    (∃ (π₀ : Path) (v₀ : Value),
      EnvRead Ω π₀ v₀ ∧ v₀.loanId = some ℓ ∧
      v₀.loanKindIdx = v.loanKindIdx ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs = PathElems.branches π.projs) ∨
    (v.loanKindIdx = 3 ∧ ℓ ∉ Ω.loanSet) := by
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, Α_c, α, τ_f, τs, rfl⟩ | ⟨vis, α, w, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
  · obtain ⟨π₀, vis₀, β, τs₀, hsource, hpos, hbranches, _, _⟩ :=
      BindingRetargets.envRead_mutLoan_origin hD (fun p hp => (hwf.bindingsWf p hp).to_allowDead) h hread
    exact Or.inl ⟨π₀, _, hsource, rfl, rfl, hpos, hbranches⟩
  · obtain ⟨π₀, vis₀, β, τs₀, hsource, hpos, hbranches⟩ :=
      BindingRetargets.envRead_cyclicMutLoan_origin h hread
    exact Or.inl ⟨π₀, _, hsource, rfl, rfl, hpos, hbranches⟩
  · rcases BindingRetargets.envRead_sharedLoan_origin_or_fresh h hread with
      ⟨π₀, vis₀, β, w₀, hsource, hpos, hbranches⟩ | hfresh
    · exact Or.inl ⟨π₀, _, hsource, rfl, rfl, hpos, hbranches⟩
    · exact Or.inr ⟨rfl, hfresh⟩
  · obtain ⟨ρ, res, vis, α, p, c, β, ts, hr, hp, hpos, htrace⟩ :=
      (BindingRetargets.reservedRecordsRel h).resLoan_origin hread
    exact Or.inl ⟨ρ, _, hr, rfl, rfl, hpos, PathElems.branches_eq_of_borrowTrace_eq htrace⟩
  · obtain ⟨ρ, vis, β, ts, c₀, hr, _, hpos, htrace⟩ :=
      (BindingRetargets.reservedRecordsRel h).cyclicResLoan_origin hread
    exact Or.inl ⟨ρ, _, hr, rfl, rfl, hpos, PathElems.branches_eq_of_borrowTrace_eq htrace⟩

private theorem BindingRetargets.loanUnique (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hslUnique : ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {α α' : Option Lifetime} {v v' : Value},
      EnvRead Ω' π (.shrLoan vis ℓ α v) →
      EnvRead Ω' π' (.shrLoan vis' ℓ α' v') → π' = π)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings) :
    ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω' π v → EnvRead Ω' π' v' →
      v.loanId = some ℓ → v'.loanId = some ℓ → π' = π := by
  intro π π' ℓ v v' hread hread' hid hid'
  have hreserved := BindingRetargets.reservedRecordsRel h
  rcases BindingRetargets.loanPullback hD hwf h hread hid with
    ⟨π₀, v₀, hsource, hid₀, hkind, hpos, hbranches⟩ | ⟨hshared, hfresh⟩
  · rcases BindingRetargets.loanPullback hD hwf h hread' hid' with
      ⟨π₀', v₀', hsource', hid₀', hkind', hpos', hbranches'⟩ | ⟨hshared', hfresh'⟩
    · have hsourceEq : π₀' = π₀ := hwf.loanUnique hsource hsource' hid₀ hid₀'
      subst hsourceEq
      have hvalue := EnvRead.det hsource hsource'
      subst hvalue
      have hsame : v.loanKindIdx = v'.loanKindIdx := by
        rw [← hkind, ← hkind']
      have htargetPos : π.pos = π'.pos := by rw [← hpos, ← hpos']
      have htargetBranches :
          PathElems.branches π.projs = PathElems.branches π'.projs := by
        rw [← hbranches, ← hbranches']
      rcases Value.loanId_eq_some_iff.mp hid with
        ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, Α_c, α, τ_f, τs, rfl⟩ |
          ⟨vis, α, w, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, _, rfl⟩
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', α'₀, α', τ'_f, τs', rfl⟩ | ⟨vis', Α_c', α', τ'_f, τs', rfl⟩ |
            ⟨vis', α', w', rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, _, rfl⟩
        · exact EnvRead.mutLoan_paths_eq_of_branches hread hread'
            htargetPos htargetBranches
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', α'₀, α', τ'_f, τs', rfl⟩ | ⟨vis', Α_c', α', τ'_f, τs', rfl⟩ |
            ⟨vis', α', w', rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, _, rfl⟩
        · simp [Value.loanKindIdx] at hsame
        · exact EnvRead.cyclicMutLoan_paths_eq_of_branches hread hread'
            htargetPos htargetBranches
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', α'₀, α', τ'_f, τs', rfl⟩ | ⟨vis', Α_c', α', τ'_f, τs', rfl⟩ |
            ⟨vis', α', w', rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, _, rfl⟩
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · exact hslUnique hread hread'
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · exact hreserved.unique true hwf.loanUnique hread hread' rfl rfl (by simp [ReservedDescriptor.Side])
            (by simp [ReservedDescriptor.Side]) rfl
        · exact hreserved.unique true hwf.loanUnique hread hread' rfl rfl (by simp [ReservedDescriptor.Side])
            (by simp [ReservedDescriptor.Side]) rfl
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · exact hreserved.unique true hwf.loanUnique hread hread' rfl rfl (by simp [ReservedDescriptor.Side])
            (by simp [ReservedDescriptor.Side]) rfl
        · exact hreserved.unique true hwf.loanUnique hread hread' rfl rfl (by simp [ReservedDescriptor.Side])
            (by simp [ReservedDescriptor.Side]) rfl
    · exact absurd (envRead_loanId_mem hsource hid₀) hfresh'
  · rcases BindingRetargets.loanPullback hD hwf h hread' hid' with
      ⟨π₀', v₀', hsource', hid₀', hkind', hpos', hbranches'⟩ | ⟨hshared', hfresh'⟩
    · exact absurd (envRead_loanId_mem hsource' hid₀') hfresh
    · obtain ⟨vis₁, ℓ₁, α₁, w₁, hv⟩ := Value.loanKindIdx_eq_three hshared
      obtain ⟨vis₂, ℓ₂, α₂, w₂, hv'⟩ := Value.loanKindIdx_eq_three hshared'
      subst hv
      subst hv'
      simp only [Value.loanId, Option.some.injEq] at hid hid'
      subst hid
      subst hid'
      exact hslUnique hread hread'

private theorem BindingRetargets.borrowUnique {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings) :
    ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω' π v → EnvRead Ω' π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π := by
  have hreserved := BindingRetargets.reservedRecordsRel h
  have pullback : ∀ {π : Path} {ℓ : LoanId} {v : Value},
      EnvRead Ω' π v → v.mutBorrowId = some ℓ →
      ∃ (π₀ : Path) (v₀ : Value),
        EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some ℓ ∧
        v₀.borrowKindIdx = v.borrowKindIdx ∧
        π₀.pos = π.pos ∧
        PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
    intro π ℓ v hread hid
    rcases Value.mutBorrowId_eq_some_iff.mp hid with
      ⟨α₀, α, τ_p_0, τ_p, w, rfl⟩ | ⟨Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, w, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    · obtain ⟨π₀, β₀, β, σ_p, w₀, hsource, hpos, htrace, _⟩ :=
        BindingRetargets.envRead_mutBorrow_origin h hread
      exact ⟨π₀, _, hsource, rfl, rfl, hpos, htrace⟩
    · obtain ⟨π₀, γ, σ_p_0, σ_p, σ_c_0, σ_c, w₀, hsource, _, hpos, htrace, _⟩ :=
        BindingRetargets.envRead_cyclicMutBorrow_origin h hread
      exact ⟨π₀, _, hsource, rfl, rfl, hpos, htrace⟩
    · obtain ⟨π₀, res₀, α₀, ts₀, β₀, g₀, f₀, hsource, hf, hpos, htrace⟩ :=
        hreserved.resBorrow_origin hread
      exact ⟨π₀, _, hsource, rfl, rfl, hpos, htrace⟩
    · obtain ⟨π₀, β₀, ts₀, g₀, f₀, hsource, hf, hpos, htrace⟩ :=
        hreserved.cyclicResBorrow_origin hread
      exact ⟨π₀, _, hsource, rfl, rfl, hpos, htrace⟩
  intro π π' ℓ v v' hread hread' hid hid'
  obtain ⟨π₀, v₀, hsource, hid₀, hkind, hpos, htrace⟩ := pullback hread hid
  obtain ⟨π₀', v₀', hsource', hid₀', hkind', hpos', htrace'⟩ :=
    pullback hread' hid'
  have hsourceEq : π₀' = π₀ := hwf.borrowUnique hsource hsource' hid₀ hid₀'
  subst hsourceEq
  have hvalue := EnvRead.det hsource hsource'
  subst hvalue
  have hsame : v.borrowKindIdx = v'.borrowKindIdx := by rw [← hkind, ← hkind']
  have htargetPos : π.pos = π'.pos := by rw [← hpos, ← hpos']
  have htargetTrace :
      PathElems.borrowTrace π'.projs = PathElems.borrowTrace π.projs := by
    rw [← htrace, ← htrace']
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨α₀, α, τ_p_0, τ_p, w, rfl⟩ | ⟨Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, w, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
    ⟨α'₀, α', τ'_p_0, τ'_p, w', rfl⟩ | ⟨Α_c', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, w', rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    · exact EnvRead.mutBorrow_paths_eq_of_trace hread hread'
        htargetPos htargetTrace
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
    ⟨α'₀, α', τ'_p_0, τ'_p, w', rfl⟩ | ⟨Α_c', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, w', rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    · simp [Value.borrowKindIdx] at hsame
    · exact EnvRead.cyclicMutBorrow_paths_eq_of_trace hread hread'
        htargetPos htargetTrace
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl

private theorem BindingRetargets.cmlToCmbData {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_l' : Path} {vis' : Bool} {ℓ : LoanId} {α' : Option Lifetime}
    {τ_f : BC.Value} {τs' : List BC.Value}
    (hloan' : EnvRead Ω' π_l' (.cyclicMutLoan vis' ℓ Α_c α' τ_f τs')) :
    ∃ (π_b' : Path) (β' : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value)
      (v'_c : Value),
      EnvRead Ω' π_b' (.cyclicMutBorrow ℓ Α_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧
      BC.Compat D τ'_c τ_f := by
  have hD := hwf.declsWf
  obtain ⟨π_l, vis, α, τs, hloan, _, _⟩ :=
    BindingRetargets.envRead_cyclicMutLoan_origin h hloan'
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hcompat⟩ := hwf.cmlToCmb hloan
  obtain ⟨π_b', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hborrow', hc, _, _, _⟩ :=
    BindingRetargets.envRead_cyclicMutBorrow_target h hborrow
  refine ⟨π_b', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hborrow', ?_⟩
  have hwb := Env.wellFormed_read_at hwf.bindingsWf hborrow
  have hwb' := Env.wellFormed_read_at (BindingRetargets.bindingsWf h) hborrow'
  exact (hc.cyclicMutBorrow_compat hD hwb hwb').symm.trans hcompat

private theorem BindingRetargets.cmbToCmlData {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_b' : Path} {ℓ : LoanId} {β' : Option Lifetime}
    {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value} {v'_c : Value}
    (hborrow' : EnvRead Ω' π_b' (.cyclicMutBorrow ℓ Α_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c)) :
    ∃ (π_l' : Path) (vis' : Bool) (α' : Option Lifetime)
      (τ_f : BC.Value) (τs' : List BC.Value),
      EnvRead Ω' π_l' (.cyclicMutLoan vis' ℓ Α_c α' τ_f τs') ∧
      BC.Compat D τ'_c τ_f := by
  have hD := hwf.declsWf
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hc, _, _, _⟩ :=
    BindingRetargets.envRead_cyclicMutBorrow_origin h hborrow'
  obtain ⟨π_l, vis, α, τ_f, τs, hloan, hcompat⟩ := hwf.cmbToCml hborrow
  obtain ⟨π_l', vis', α', τs', hloan', _, _⟩ :=
    BindingRetargets.envRead_cyclicMutLoan_target h hloan
  refine ⟨π_l', vis', α', τ_f, τs', hloan', ?_⟩
  have hwb := Env.wellFormed_read_at hwf.bindingsWf hborrow
  have hwb' := Env.wellFormed_read_at (BindingRetargets.bindingsWf h) hborrow'
  exact (hc.cyclicMutBorrow_compat hD hwb hwb').symm.trans hcompat

/-- WF-CYCLE survives retargeting. The containment itself is *not* transported;
    it is rebuilt from the general path fact
    `EnvRead.cyclicMutBorrow_contains_of_branches_prefix`, whose only input is
    that the retargeted borrow's `branches` still sit below the retargeted
    loan's — and `branches` is exactly what both transports preserve. -/
private theorem RetargetedBindings.closedCycles {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hclosed : Env.ClosedCycles Ω)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings) :
    Env.ClosedCycles Ω' := by
  apply Env.ClosedCycles.of_roots
  intro i v hl
  obtain ⟨b, hg, he⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨source, hg₀, hrel⟩ := BindingRetargets.getElem?_target h hg
  have hl₀ : Ω.lookup i = some source.2 := by simp only [Env.lookup, hg₀, Option.map_some]
  have hc := hrel.2.2.1.closedCycles (hclosed.root hl₀)
  simpa only [he] using hc

private theorem BindingRetargets.namespaceOrigin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings)
    {π : Path} {v : Value} {a : NamespaceAtom} (hr : EnvRead Ω' π v)
    (ha : a ∈ v.namespaceAtoms) :
    ∃ π₀ w, EnvRead Ω π₀ w ∧ a.At w := by
  cases hr with
  | @base root hlook hread =>
      obtain ⟨binding, hget, he⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨source, hsource, hrel⟩ := BindingRetargets.getElem?_target h hget
      have hm := hread.namespaceAtoms ha
      rw [← he] at hm
      obtain ⟨P, w, hr, hat⟩ := Value.namespaceAtoms_read
        (hrel.2.2.1.namespaceAtoms hm)
      refine ⟨⟨π.pos, P⟩, w, .base ?_ hr, hat⟩
      simp only [Env.lookup, hsource, Option.map_some]

private theorem BindingRetargets.symbolicOrigin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings)
    {π : Path} {s : SymbolId} {vis : Bool} {lv : Literal}
    (hr : EnvRead Ω' π (.lit (some (s, vis)) lv)) :
    ∃ π₀ vis₀ lv₀, EnvRead Ω π₀ (.lit (some (s, vis₀)) lv₀) ∧ lv₀.lit = lv.lit := by
  obtain ⟨π₀, w, hr₀, ha⟩ := BindingRetargets.namespaceOrigin h hr
    (a := .symbolic s lv.lit) (by simp [Value.namespaceAtoms])
  cases w with
  | lit q lv₀ =>
      cases q with
      | none => cases ha
      | some tag =>
          obtain ⟨t, vis₀⟩ := tag
          obtain ⟨rfl, he⟩ := ha
          exact ⟨π₀, vis₀, lv₀, hr₀, he.symm⟩
  | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resLoan | resBorrow | activatedResLoan | ghost | activatedResBorrow
  | cyclicResLoan | cyclicResBorrow | box | adt | bot | ifThenElse | fnPtr =>
      cases ha

private theorem BindingRetargets.conditionalOrigin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings)
    {π : Path} {s : SymbolId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Value}
    (hr : EnvRead Ω' π (.ifThenElse s b v τ_i_0 τ)) :
    ∃ π₀ v₀ τ₀_i_0 τ₀, EnvRead Ω π₀ (.ifThenElse s b v₀ τ₀_i_0 τ₀) := by
  obtain ⟨π₀, w, hr₀, ha⟩ := BindingRetargets.namespaceOrigin h hr
    (a := .conditional s b) (by simp [Value.namespaceAtoms])
  cases w with
  | ifThenElse t b₀ v₀ τ₀_i_0 τ₀ =>
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨π₀, v₀, τ₀_i_0, τ₀, hr₀⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resLoan | resBorrow | activatedResLoan | ghost | activatedResBorrow
  | cyclicResLoan | cyclicResBorrow | box | adt | bot | fnPtr =>
      cases ha

/-- The content keeping a retargeting records for each binding, by position. -/
private theorem RetargetedBindings.keep_getElem? {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {source target : List (Binder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target) :
    ∀ {i : Nat} {b' : Binder × Value}, target[i]? = some b' →
      ∃ b, source[i]? = some b ∧ Value.CyclicContentsKept D Δ Γ b.2 b'.2 := by
  induction h with
  | nil =>
      intro i b' hget
      simp at hget
  | cons _ hkeep _ _ ih =>
      intro i b' hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          exact ⟨_, rfl, hkeep⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget ⊢
          exact ih hget

/-- A retargeting keeps the retained values of the cyclic families of the environment. -/
theorem RetargetedBindings.cyclicContentsKept {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {Λ : Finset LoanId}
    (h : RetargetedBindings D Δ Γ Ω Λ Ω.bindings Ω'.bindings) :
    Env.CyclicContentsKept D Δ Γ Ω Ω' := by
  have hkeepAt : ∀ {pos : Nat} {root' : Value}, Ω'.lookup pos = some root' →
      ∃ root, Ω.lookup pos = some root ∧ Value.CyclicContentsKept D Δ Γ root root' := by
    intro pos root' hlook
    obtain ⟨⟨b', v'⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hlook
    simp only at hv
    subst hv
    obtain ⟨⟨b, v⟩, hget₀, hkeep⟩ := h.keep_getElem? hget
    refine ⟨v, ?_, hkeep⟩
    unfold Env.lookup
    rw [hget₀]
    rfl
  constructor
  case left =>
    intro π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c' hr
    cases hr with
    | base hlook hread =>
        obtain ⟨root, hlook₀, hkeep⟩ := hkeepAt hlook
        obtain ⟨R₀, β₀, σ_p_0, σ_p, σ_c_0, σ_c, c, hR₀, htr⟩ := hkeep.1 hread
        exact ⟨⟨π.pos, R₀⟩, β₀, σ_p_0, σ_p, σ_c_0, σ_c, c, EnvRead.base hlook₀ hR₀, htr⟩
  case right =>
    intro π vis ℓ Α_c β₀ β τ_f τs c' hr
    cases hr with
    | base hlook hread =>
        obtain ⟨root, hlook₀, hkeep⟩ := hkeepAt hlook
        obtain ⟨R₀, vis₀, β', σ_f, σs, c, hR₀, htr⟩ := hkeep.2 hread
        exact ⟨⟨π.pos, R₀⟩, vis₀, β', σ_f, σs, c, EnvRead.base hlook₀ hR₀, htr⟩

/-- `RetargetedBindings.wellFormedAndLive` for a retargeting that keeps the retained values of
    the cyclic families (`Env.CyclicContentsKept`): the content conjuncts (P-SHV) are carried
    over, since the loans keep their base future types and the borrows their promised types. -/
theorem RetargetedBindings.wellFormedAndLive_of_kept (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hkeep : Env.CyclicContentsKept D Δ Γ Ω Ω') :
    Env.WellFormedAndLive D Δ Γ Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  have hr := BindingRetargets.reservedRecordsRel hpointwise
  exact {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := BindingRetargets.bindingsWf hpointwise
    mlToMb := BindingRetargets.mlToMbData hD hwf hpointwise
    mbToMl := BindingRetargets.mbToMlData hD hwf hpointwise
    cmlToCmb := BindingRetargets.cmlToCmbData hwf hpointwise
    cmbToCml := BindingRetargets.cmbToCmlData hwf hpointwise
    rlToRb := by
      intro π_l res vis ℓ a₀ b₀ β α p f ts c hl
      obtain ⟨ρ_l, res₀, vis₀, α₀, p₀, c₀, β₀, ts₀, hl₀, hp₀, hpos, htrace⟩ := hr.resLoan_origin hl
      obtain ⟨ρ_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRb hl₀
      obtain ⟨π_b, res_b', α_b', ts_b', β_b', g_b', f_b', hb', hf', hpos', htrace'⟩ :=
        hr.resBorrow_target hb
      exact ⟨π_b, res_b', α_b', β_b', p_b, g_b', f_b', ts_b', hb', .transRule hp₀ hp,
        .transRule hf' hf⟩
    rbToRl := by
      intro π_b res_b ℓ a₀ α b₀ β p g f ts hb
      obtain ⟨ρ_b, res₀, α₀, ts₀, β₀, g₀, f₀, hb₀, hf₀, hpos, htrace⟩ := hr.resBorrow_origin hb
      obtain ⟨ρ_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRl hb₀
      obtain ⟨π_l, res', vis', α_l', p_l', c', β_l', ts_l', hl', hp', hpos', htrace'⟩ := hr.resLoan_target hl
      exact ⟨π_l, res', vis', α_l', β_l', p_l', f_l, ts_l', c', hl', .transRule hp' hp, .transRule hf₀ hf⟩
    crlToCrb := by
      intro π_l vis ℓ Α_c b₀ β f ts c hl
      obtain ⟨ρ_l, vis₀, β₀, ts₀, c₀, hl₀, hc, hpos, htrace⟩ := hr.cyclicResLoan_origin hl
      obtain ⟨ρ_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrb hl₀
      obtain ⟨π_b, β_b', ts_b', g_b', f_b', hb', hf', hpos', htrace'⟩ :=
        hr.cyclicResBorrow_target hb
      have hwk := (Env.wellFormed_read_at hwf.bindingsWf hl₀).2.2.2.1.weak hD
      have hcc := (Value.ContentRel.weak_compat hc hD hwk).2
      exact ⟨π_b, β_b', g_b', f_b', p, ts_b', hb',
        CompatType.reservedPayload (hcc.symm.trans (HasType.reservedCompat hD hwk ht)),
        .transRule hf' hf⟩
    crbToCrl := by
      intro π_b ℓ Α_c b₀ β g f p ts hb
      obtain ⟨ρ_b, β₀, ts₀, g₀, f₀, hb₀, hf₀, hpos, htrace⟩ := hr.cyclicResBorrow_origin hb
      obtain ⟨ρ_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrl hb₀
      obtain ⟨π_l, vis', β_l', ts_l', c', hl', hc, hpos', htrace'⟩ := hr.cyclicResLoan_target hl
      have hwk := (Env.wellFormed_read_at hwf.bindingsWf hl).2.2.2.1.weak hD
      have hcc := (Value.ContentRel.weak_compat hc hD hwk).2
      exact ⟨π_l, vis', β_l', f_l, ts_l', c', hl',
        CompatType.reservedPayload (hcc.symm.trans (HasType.reservedCompat hD hwk ht)),
        .transRule hf₀ hf⟩
    loanUnique := BindingRetargets.loanUnique hD hwf
      (hbindings.envSharedLoanUnique hwf) hpointwise
    borrowUnique := BindingRetargets.borrowUnique hwf hpointwise
    sbToSl := hbindings.sbToSl hD hwf (hbindings.envSharedLoanUnique hwf)
    symbolicAgreement := fun hr hr' => by
      obtain ⟨π₀, vis₀, lv₀, hr₀, he₀⟩ := BindingRetargets.symbolicOrigin hpointwise hr
      obtain ⟨π₁, vis₁, lv₁, hr₁, he₁⟩ := BindingRetargets.symbolicOrigin hpointwise hr'
      exact he₀.symm.trans ((hwf.symbolicAgreement hr₀ hr₁).trans he₁)
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨π₀, vis₀, lv₀, hr₀, he₀⟩ := BindingRetargets.symbolicOrigin hpointwise hr
      obtain ⟨π₁, v₁, τ₁_i_0, τ₁, hr₁⟩ := BindingRetargets.conditionalOrigin hpointwise hr'
      exact he₀.symm.trans (hwf.symbolicConditionalAgreement hr₀ hr₁)
    conditionalAgreement := fun hr hr' => by
      obtain ⟨π₀, v₀, τ₀_i_0, τ₀, hr₀⟩ := BindingRetargets.conditionalOrigin hpointwise hr
      obtain ⟨π₁, v₁, τ₁_i_0, τ₁, hr₁⟩ := BindingRetargets.conditionalOrigin hpointwise hr'
      exact hwf.conditionalAgreement hr₀ hr₁
    allLive := BindingRetargets.allValidLifetimes hpointwise
    cmbContent := by
      intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c' hb
      obtain ⟨π₀, β₀, σ_p_0, σ_p, σ_c_0, σ_c, c, hb₀, htr⟩ := hkeep.1 hb
      obtain ⟨π_l, vis, α, τ_f, τs, hl, hty⟩ := hwf.cmbContent hb₀
      obtain ⟨π_l', vis', α', τs', hl', -, -⟩ :=
        BindingRetargets.envRead_cyclicMutLoan_target hpointwise hl
      exact ⟨π_l', vis', α', τ_f, τs', hl', htr hty⟩
    crlContent := by
      intro π_l vis ℓ Α_c b₀ β f ts c' hl
      obtain ⟨π₀, vis₀, β', σ_f, σs, c, hl₀, htr⟩ := hkeep.2 hl
      obtain ⟨ρ_b, β_b, f_b_0, f_b, p, ts_b, hb, ht⟩ := hwf.crlContent hl₀
      obtain ⟨π_b, β_b', ts_b', g_b', f_b', hb', -, -, -⟩ :=
        hr.cyclicResBorrow_target hb
      exact ⟨π_b, β_b', g_b', f_b', p, ts_b', hb', htr ht⟩
  }

theorem RetargetedBindings.wellFormedAndLive (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings) :
    Env.WellFormedAndLive D Δ Γ Ω' := by
  exact hbindings.wellFormedAndLive_of_kept hD hwf hbindings.cyclicContentsKept

private theorem SubtypeSteps.sharedHiddenConstraints_eq {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : SubtypeSteps D Δ Γ v v') (Γ' : LftCtx) (m : BC.ExtSubtypeMode) :
    Value.sharedHiddenConstraints Γ' m v' = Value.sharedHiddenConstraints Γ' m v := by
  induction h with
  | refl => rfl
  | step hs => exact hs.sharedHiddenConstraints_eq Γ' m
  | trans _ _ ih₀₁ ih₁₂ => rw [ih₁₂, ih₀₁]

/-- `shc_closed` survives a retargeting: every shared borrow of `Ω'` has its origin in `Ω`,
    whose loan retargets (by subtyping steps, which keep the recorded constraints) to the
    unique loan of `Ω'`. -/
private theorem RetargetedBindings.shcClosed (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hwf' : Env.WellFormedAndLive D Δ Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hshc : ShcClosed Γ Ω) : ShcClosed Γ Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hα hl c hc
  obtain ⟨π_b₀, α₁, τ₁, hborrow, -, -, -, -⟩ :=
    BindingRetargets.envRead_sharedBorrow_origin hD
      (fun p hp => (hwf.bindingsWf p hp).to_allowDead) hpointwise hb
  obtain ⟨π_l₀, vis₀, β, w_l, hloan, hα₀β, -⟩ := hwf.sbToSl hborrow
  have husable : UsableSharedLifetime Γ β := ⟨α₀, (hwf.allLive_of_envRead hborrow).1, hα₀β⟩
  obtain ⟨π_l', vis', γ, v_l', hloan', -, -, -, hsteps⟩ :=
    hbindings.envRead_sharedLoan_target hloan husable
  have hπ : π_l' = π_l := hwf'.loanUnique hl hloan' rfl rfl
  subst hπ
  have hv := hl.det hloan'
  simp only [Value.shrLoan.injEq] at hv
  obtain ⟨-, -, -, rfl⟩ := hv
  have heq := hsteps.sharedHiddenConstraints_eq Γ (.sharedExists (some α₀))
  exact hshc π_b₀ ℓ α₀ τ₀ α₁ τ₁ π_l₀ vis₀ β w_l hborrow hα hloan c (heq ▸ hc)

private theorem ContentSteps.hiddenSegTargets {Δ : TyVarCtx} {a b : Value}
    (h : ContentSteps D Δ a b) : Value.HiddenSegTargets a b := by
  induction h with
  | refl => exact Value.HiddenSegTargets.refl
  | tail _ hs ih =>
      obtain ⟨Γx, Α, Λ, hs⟩ := hs
      exact ih.trans hs.hiddenSegTargets

private theorem SubtypeSteps.contentSteps {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (h : SubtypeSteps D Δ Γ a b) : ContentSteps D Δ a b := by
  induction h with
  | refl => exact .refl
  | step hs => exact .single ⟨_, _, _, hs⟩
  | trans _ _ ih₀₁ ih₁₂ => exact ih₀₁.trans ih₁₂

/-- A member of the left list of `List.Forall₂` has a related member in the right list. -/
private theorem forall₂_exists_of_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {a : α}, a ∈ l₁ → ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hab hrest, _, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self .., hab⟩
      · obtain ⟨b, hb, hr⟩ := forall₂_exists_of_mem hrest h
        exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- `hidden_constraints_valid` survives a retargeting. The justifying shared loan `SL(ℓ, ρ, _)`
    of a hidden constraint `λ ≤ η` is kept with a larger lifetime: `λ` is live (constraints
    relate live lifetimes), so `ρ ≥ λ` is not dead and Subtype-SharedLoan-Dead-Left cannot drop
    it. The logical read below it transports segment by segment (`Subtype.hiddenSegTargets`),
    its jumps through the retargeted cyclic pairs. -/
private theorem RetargetedBindings.hiddenConstraintsValid {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hhcv : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  intro c hc
  obtain ⟨v_l, v, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hroot, hlog⟩ := hhcv c hc
  have hlive : c.shorter ∈ Γ.live :=
    (Γ.liveValid c (Finset.mem_filter.mp hc).1).1
  obtain ⟨v_l', hroot', hsteps⟩ : ∃ v_l', HiddenRoot Γ Ω' c.shorter v_l' ∧
      SubtypeSteps D Δ Γ v_l v_l' := by
    cases hroot with
    | sharedLoan hloan hlamρ =>
        obtain ⟨π_l', vis', β, v_l', hloan', -, -, hρβ, hsteps⟩ :=
          hbindings.envRead_sharedLoan_target hloan ⟨c.shorter, hlive, hlamρ⟩
        exact ⟨v_l', .sharedLoan hloan' (.trans hlamρ hρβ), hsteps⟩
    | anon hm =>
        obtain ⟨⟨b, v_l'⟩, hm', hb, -, hsub, -⟩ := forall₂_exists_of_mem hpointwise hm
        simp only at hb
        subst hb
        exact ⟨v_l', .anon hm', .step hsub⟩
    | bot hr =>
        obtain ⟨π', v_l', τ', hr', hsteps⟩ := hbindings.envRead_bot_target hr
        exact ⟨v_l', .bot hr', hsteps⟩
  have hseg : ∀ {u u' w : Value} {P : PathElems}, ContentSteps D Δ u u' → Read u P w →
      HiddenPathConds Γ c.shorter u P → Value.HiddenKey w w →
      ∃ P' w', Read u' P' w' ∧ HiddenPathConds Γ c.shorter u' P' ∧ Value.HiddenKey w w' := by
    intro u u' w P hR hr hP hk
    obtain ⟨P', w', hr', hk', hc'⟩ := hR.hiddenSegTargets.read hr hk
    exact ⟨P', w', hr', hc' Γ c.shorter hP, hk'⟩
  obtain ⟨w', hlog', hkey⟩ := hlog.transportE id (ContentSteps D Δ) Value.HiddenKey
    (fun w => Value.HiddenKey w w) (fun _ h => h) hseg (fun h => h)
    (fun hb => by
      obtain ⟨π', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hb', hcr, -⟩ :=
        BindingRetargets.envRead_cyclicMutBorrow_target hpointwise hb
      exact ⟨π', _, β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hb', hcr⟩)
    (fun h => h)
    (fun hl => by
      obtain ⟨π', vis₁, β₁, ts₁, c₁, hl', hcs, -, -⟩ :=
        (BindingRetargets.reservedRecordsRel hpointwise).cyclicResLoan_target hl
      exact ⟨π', vis₁, _, β₁, _, ts₁, c₁, hl', hcs⟩)
    ⟨_, _, _, _, _, rfl⟩ ⟨_, _, _, _, _, _, rfl⟩ ⟨_, _, _, _, _, _, rfl⟩
    hsteps.contentSteps
  obtain ⟨T', n', cons', αs'?, τs', vs', rfl⟩ := hkey
  exact ⟨v_l', _, ⟨T', n', cons', αs'?, τs', vs', ηs, rfl, hη⟩, hroot', hlog'⟩

/-- The ADT values read in a well-formed value have a declared type and a hidden list which
    instantiates the existential lifetimes of their constructor, or is empty for an unfolded
    constructor application. -/
theorem Value.WellFormed.adtShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) {P : PathElems} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} (hr : Read v P (.adt T n cons αs? τs vs ηs)) :
    ∃ T_d, D.HasTypeDecl T T_d ∧
      (ηs.length = (T_d.ctorExists n).length ∨ (ηs = [] ∧ cons = true)) := by
  obtain ⟨Α', hw⟩ := hwf.read hr hD
  simp only [Value.WellFormed] at hw
  obtain ⟨⟨T_d, hd, -, -, -, -, hcons, hfields⟩, -, -⟩ := hw
  refine ⟨T_d, hd, ?_⟩
  cases cons with
  | true =>
      rcases hcons rfl with h | h
      case inl => exact .inr ⟨h, rfl⟩
      case inr => exact .inl h
  | false =>
      exact .inl ((hfields _ rfl).2.2 rfl).2.1

/-- A retargeting keeps the ADT hidden lists of the environment (`Subtype.hiddenAdtM_eq`,
    binding by binding). -/
theorem RetargetedBindings.hiddenAdtM_eq {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {Λ : Finset LoanId} (hbindings : RetargetedBindings D Δ Γ Ω Λ Ω.bindings Ω'.bindings) :
    Ω'.hiddenAdtM = Ω.hiddenAdtM := by
  have key : ∀ {l l' : List (Binder × Value)}, List.Forall₂ (BindingRetargets D Δ Γ Ω) l l' →
      l'.map (fun bv => bv.2.hiddenAdtM) = l.map (fun bv => bv.2.hiddenAdtM) := by
    intro l l' h
    induction h with
    | nil => rfl
    | cons hh _ ih =>
        simp only [List.map_cons]
        rw [hh.2.2.1.hiddenAdtM_eq, ih]
  unfold Env.hiddenAdtM
  rw [key hbindings.forall₂]

/-- **`hidden_wf` of a retargeted environment.** The ADT hidden lists are kept
    (`RetargetedBindings.hiddenAdtM_eq`), so their distinctness carries over from the source;
    the hidden lists have the shape of their constructor by the well-formedness of the targets;
    the hidden lifetimes of the targets and the BC images of the named targets are given. -/
theorem RetargetedBindings.hiddenWf (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hdist : Ω.HiddenListsDistinct)
    (hH' : ∀ p ∈ Ω'.bindings, ∀ a ∈ p.2.hiddenOf, a ∈ Γ.hidden)
    (hnamed' : ∀ x w, (.named x, w) ∈ Ω'.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅) :
    HiddenWf D Γ Ω' := by
  have hpointwise := hbindings.forall₂
  have hwfT : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅ := by
    have key : ∀ {l l' : List (Binder × Value)}, List.Forall₂ (BindingRetargets D Δ Γ Ω) l l' →
        ∀ p ∈ l', p.2.WellFormed D Δ Γ ∅ := by
      intro l l' h
      induction h with
      | nil => intro p hp; cases hp
      | cons hh _ ih =>
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hh.2.2.2.2.1
          · exact ih p hp
    exact key hpointwise
  have hdist' : Ω'.HiddenListsDistinct :=
    Env.HiddenListsDistinct.of_nodup (hbindings.hiddenAdtM_eq ▸ hdist.nodup)
  refine ⟨?_, ⟨hdist'.1, hdist'.2, ?_⟩, hnamed'⟩
  · intro π T n cons αs? τs vs ηs hr
    obtain ⟨hlook, hread⟩ := hr
    obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
    exact (hwfT _ hb).adtShape hD hread
  · intro x hx
    obtain ⟨bv, hbv, hx⟩ := Env.mem_hiddenOf_bindings.mp (Multiset.mem_toFinset.mp hx)
    exact hH' bv hbv x hx

/-- **The simulation invariant is re-established across an arbitrary
    retargeting, from a permissive source.**

    The variant of `RetargetedBindings.simInvariant` that takes the source's
    well-formedness at `allowDead = true` instead of a full `Env.SimInvariant`.
    The lifetime-ending phase exits at the permissive mode
    (`Env.ReorgInvariant.finish`), so its closing `Reorg-Subtype` step — the drop
    of the hidden shared loans at `∅` — has nothing stronger available.

    Nothing in the re-establishment reads the source's mode: `allowDead` reaches
    `Env.WellFormed` only through `bindingsWf`, and every consumer of a source
    binding goes through `Value.WellFormed.read`, which already lands at the
    permissive mode. -/
theorem RetargetedBindings.simInvariantParts_of_permissive_hidden (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hfrozen : Env.OuterFramesFrozen Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hhcv : HiddenConstraintsValid Γ Ω)
    (hdist : Ω.HiddenListsDistinct) (hkept : BindingsHiddenKept Γ Ω'.bindings) :
    Env.CoreSimInvariant D Δ Γ [] Ω' ∧ Env.ClosedCycles (Env.consAnonList [] Ω') ∧
      (Env.consAnonList [] Ω').BorrowDepAcyclic ∧ HiddenWf D Γ (Env.consAnonList [] Ω') ∧
      HiddenConstraintsValid Γ (Env.consAnonList [] Ω') ∧
      CyclicSetsCovered Γ (Env.consAnonList [] Ω') := by
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  have hconsΩ' : Env.consAnonList [] Ω' = Ω' := by simp [Env.consAnonList]
  refine ⟨⟨?_, BindingRetargets.anonDroppable hpointwise hdrop, hfrozen⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hconsΩ']
    exact hbindings.wellFormedAndLive hD hwf
  · rw [hconsΩ']
    exact RetargetedBindings.closedCycles hclosed hpointwise
  · rw [hconsΩ']
    intro ℓ n hcycle
    exact hbindings.borrowDepAcyclic hD hwf.toWellFormed
      (hbindings.wellFormedAndLive hD hwf).toWellFormed hacyc hcycle
  · rw [hconsΩ']
    exact hbindings.hiddenWf hD hdist hkept.1 hkept.2
  · rw [hconsΩ']
    exact hbindings.hiddenConstraintsValid hhcv
  · -- TODO(exadt-w3): `cyclic_sets_covered(Γ, Ω')` of the retargeted environment; needs
    -- `cyclic_sets_covered(Γ, Ω)` as a hypothesis of this helper, then as in
    -- `RetargetedBindings.simInvariant`.
    exact sorry

/-- `RetargetedBindings.simInvariantParts_of_permissive_hidden` without the hidden facts of
    the source and of the targets. -/
theorem RetargetedBindings.simInvariantParts_of_permissive (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hfrozen : Env.OuterFramesFrozen Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hhcv : HiddenConstraintsValid Γ Ω) :
    Env.CoreSimInvariant D Δ Γ [] Ω' ∧ Env.ClosedCycles (Env.consAnonList [] Ω') ∧
      (Env.consAnonList [] Ω').BorrowDepAcyclic ∧ HiddenWf D Γ (Env.consAnonList [] Ω') ∧
      HiddenConstraintsValid Γ (Env.consAnonList [] Ω') ∧
      CyclicSetsCovered Γ (Env.consAnonList [] Ω') :=
  /- TODO(exadt-w3): the distinctness of the hidden lists of `Ω` and the hidden facts of the
     targets (`BindingsHiddenKept`: their hidden lifetimes are hidden, the BC images of the
     named ones mention none). The callers of this form do not carry them: the ending phase
     (`Env.dropDeadHidden_resaturate_sim`; `Env.ReorgHiddenInv` has the distinctness and
     `hidden(Ω) ⊆ hidden(Γ)` of the ending output, not the named clause of `hidden_wf`), and
     `EnvWrite.retarget_preserves` (nothing bounds the retained lists or the BC image of the
     written value). Callers that have them use `simInvariantParts_of_permissive_hidden`. -/
  hbindings.simInvariantParts_of_permissive_hidden hD hwf hdrop hclosed hacyc hfrozen hhcv
    sorry sorry

/-- `RetargetedBindings.simInvariantParts_of_permissive` with the closure of the hidden
    constraints, transported to the retargeted environment. -/
theorem RetargetedBindings.simInvariant_of_permissive (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hfrozen : Env.OuterFramesFrozen Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hshc : ShcClosed Γ Ω) (hhcv : HiddenConstraintsValid Γ Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨hcore, hcc, hac, hhwf, hhcv', hcov⟩ :=
    hbindings.simInvariantParts_of_permissive hD hwf hdrop hclosed hacyc hfrozen hhcv
  have hconsΩ' : Env.consAnonList [] Ω' = Ω' := by simp [Env.consAnonList]
  refine ⟨hcore, hcc, hac, hhwf, hhcv', hcov, ?_⟩
  rw [hconsΩ']
  exact hbindings.shcClosed hD hwf (hbindings.wellFormedAndLive hD hwf) hshc

/-- `RetargetedBindings.simInvariant_of_permissive` with the hidden facts of the source and of
    the targets, from which `hidden_wf` of the retargeted environment follows. -/
theorem RetargetedBindings.simInvariant_of_permissive_hidden (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hfrozen : Env.OuterFramesFrozen Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hshc : ShcClosed Γ Ω) (hhcv : HiddenConstraintsValid Γ Ω)
    (hdist : Ω.HiddenListsDistinct) (hkept : BindingsHiddenKept Γ Ω'.bindings) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨hcore, hcc, hac, hhwf, hhcv', hcov⟩ :=
    hbindings.simInvariantParts_of_permissive_hidden hD hwf hdrop hclosed hacyc hfrozen hhcv
      hdist hkept
  have hconsΩ' : Env.consAnonList [] Ω' = Ω' := by simp [Env.consAnonList]
  refine ⟨hcore, hcc, hac, hhwf, hhcv', hcov, ?_⟩
  rw [hconsΩ']
  exact hbindings.shcClosed hD hwf (hbindings.wellFormedAndLive hD hwf) hshc

private theorem RetargetedBindings.simInvariant (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfrozen : Env.OuterFramesFrozen Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings) (hkept : BindingsHiddenKept Γ Ω'.bindings) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf := (hconsΩ₀ ▸ hinv.core.wellFormedAndLive).mono_allowDead
  have hwf' := hbindings.wellFormedAndLive hD hwf
  refine ⟨⟨hwf',
    BindingRetargets.anonDroppable
      hpointwise hinv.core.anonDroppable, hfrozen⟩, ?_,
    hbindings.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed
      hinv.borrowDepAcyclic, ?_, ?_, ?_, ?_⟩
  · have hconsΩ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hconsΩ' : Env.consAnonList [] Ω' = Ω' := by simp [Env.consAnonList]
    have hclosed : Env.ClosedCycles Ω := hconsΩ ▸ hinv.closedCycles
    rw [hconsΩ']
    exact RetargetedBindings.closedCycles hclosed hpointwise
  · have hconsΩ' : Env.consAnonList [] Ω' = Ω' := by simp [Env.consAnonList]
    have hwfH : HiddenWf D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    rw [hconsΩ']
    exact hbindings.hiddenWf hD hwfH.hiddenListsDistinct hkept.1 hkept.2
  · have hconsΩ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hconsΩ' : Env.consAnonList [] Ω' = Ω' := by simp [Env.consAnonList]
    rw [hconsΩ']
    exact hbindings.hiddenConstraintsValid (hconsΩ ▸ hinv.hiddenConstraintsValid)
  · -- TODO(exadt-w3): `cyclic_sets_covered(Γ, Ω')` preserved by Reorg-Subtype: the cyclic
    -- pairs of `Ω'` are those of `Ω` with the same `Α_c` (cyclic values are only retargeted
    -- in their types); an anchor walk of `Ω` maps to one of `Ω'` whose set retargets the old
    -- one (a visible shared loan made invisible is replaced by its justifier, an enlarged one
    -- by the larger lifetime). Needs every such replacement to be kept or in `toBC(Γ).live`
    -- (`reports/exadt-cyclic-pair.md` §4.2–4.3: the tracked-witness invariant).
    exact sorry
  · have hconsΩ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hconsΩ' : Env.consAnonList [] Ω' = Ω' := by simp [Env.consAnonList]
    rw [hconsΩ']
    exact hbindings.shcClosed hD hwf hwf' (hconsΩ ▸ hinv.shcClosed)

private theorem Env.exists_retargeted_step {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r') (hnh : BCEnvHiddenFree Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω' : Env,
      Reorg D Δ Γ Ω Γ Ω' ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅) ∧
      Env.AllValidLifetimes Γ Ω' ∧
      Env.AnonDroppable D Δ Γ Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨Ω', hretarget, hframes, hto, -, -⟩ :=
    Env.exists_retargeted hinv hsub hall hnh hD
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hretarget.forall₂
  have henvSubtype : EnvSubtype D Δ (.ext Γ) Ω Ω' :=
    hretarget.envSubtype hframes
  have hall' : Env.AllValidLifetimes Γ Ω' :=
    BindingRetargets.allValidLifetimes hpointwise
  exact ⟨Ω',
    Reorg.single (DirectReorg.subtype rfl henvSubtype hall'),
    BindingRetargets.bindingsWf hpointwise, hall',
    BindingRetargets.anonDroppable hpointwise hinv.core.anonDroppable, hto⟩

/-- Checked retargeting, retaining the actual subtype step and its binding
    witness for clients that also transport counted dependencies. -/
theorem Env.exists_retargeted_subtype {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r') (hnh : BCEnvHiddenFree Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω' : Env,
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      EnvSubtype D Δ (.ext Γ) Ω Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨Ω', hbindings, hframes, hto, hfrozen, hkept⟩ :=
    Env.exists_retargeted hinv hsub hall hnh hD
  exact ⟨Ω', hbindings, hbindings.envSubtype hframes,
    hbindings.simInvariant hD hinv hfrozen hkept, hto⟩

/-- The checked construction changes only the current frame's bindings,
    retaining the exact original tail, not merely its frame-marker shape. -/
theorem Env.exists_retargeted_subtype_withCurFrame {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r') (hnh : BCEnvHiddenFree Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ out : List (Binder × Value),
      RetargetedBindings D Δ Γ Ω Ω.loanSet
        Ω.bindings (Ω.withCurFrame out).bindings ∧
      EnvSubtype D Δ (.ext Γ) Ω (Ω.withCurFrame out) ∧
      Env.SimInvariant D Δ Γ [] (Ω.withCurFrame out) ∧
      (Ω.withCurFrame out).toBC = Ω_r' := by
  obtain ⟨out, hr, hf, ht, ho, hk⟩ :=
    Env.exists_retargeted_withCurFrame hinv hsub hall hnh hD
  exact ⟨out, hr, hr.envSubtype hf, hr.simInvariant hD hinv ho hk, ht⟩

theorem Env.exists_retargeted_sim {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r') (hnh : BCEnvHiddenFree Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω' : Env,
      Reorg D Δ Γ Ω Γ Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨Ω', _, hsubtype, hinv', hto⟩ :=
    Env.exists_retargeted_subtype hinv hsub hall hnh hD
  exact ⟨Ω',
    Reorg.single (DirectReorg.subtype
      rfl hsubtype hinv'.core.wellFormedAndLive.allLive),
    hinv', hto⟩

end BorrowCheck.LLBCA

end
