module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqHide418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedTransport
public import BorrowCheck.LLBCA.Proofs.Typing.PinOrigin
public import BorrowCheck.LLBCA.Proofs.Typing.MbOrigin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepBlocked
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepAnchored
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.RetargetComplete
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.R3Forall2
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenG7
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SimKitRetarget
public import BorrowCheck.LLBCA.Proofs.RetargetPinnedLinks
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PinsPending
public import BorrowCheck.LLBCA.Proofs.Typing.InvisibleBorrows
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NotSubject
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitRelocate
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedBasic

@[expose] public section

namespace BorrowCheck.LLBCA

private inductive NamespaceAtom where
  | literal (lit : BC.Literal.Val)
  | symbolic (s : SymbolicId) (lit : BC.Literal.Val)
  | conditional (s : SymbolicId) (b : Bool)

/-- Physical scalar observations only; embedded BC annotations are not children. -/
private def Value.namespaceAtoms : Value → List NamespaceAtom
  | .lit none lv => [.literal lv.lit]
  | .lit (some (s, _)) lv => [.literal lv.lit, .symbolic s lv.lit]
  | .ifThenElse s b v _ _ => .conditional s b :: v.namespaceAtoms
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => vs.flatMap Value.namespaceAtoms
  | .var _ v | .box v | .mutBorrow _ _ _ _ _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _
  | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v
  | .cyclicResLoan _ _ _ _ _ _ _ v => v.namespaceAtoms
  | .bot ov _ | .deadMutBorrow _ _ _ _ _ ov | .deadShrBorrow _ _ _ ov =>
      match ov with
      | none => []
      | some v => v.namespaceAtoms
  | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. | .fnPtr .. => []

private theorem Subtype.namespaceAtoms {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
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
  case literalValue | cyclicMutBorrow | pinnedMutBorrow | shrBorrow
    | mutLoan | cyclicMutLoan | resBorrow
    | cyclicResBorrow | cyclicResLoan | botBotEmpty
    | activatedResBorrowRight | activatedResLoanRight | fnPtr =>
      intros
      subst_vars
      simpa only [Value.namespaceAtoms] using List.Subset.refl _
  case deadMutBorrow =>
      intro Α Λ v v' α β τ_p_0 p p' τ_c_0 c c' v? hv hv' hg hp hc
      subst_vars
      cases v? with
      | none => simp only [Value.namespaceAtoms, List.Subset.refl]
      | some w => simp only [Value.namespaceAtoms, List.Subset.refl]
  case deadShrBorrow =>
      intro Α Λ v v' α β τ₀ τ τ' v? hv hv' hg hs
      subst_vars
      cases v? with
      | none => simp only [Value.namespaceAtoms, List.Subset.refl]
      | some w => simp only [Value.namespaceAtoms, List.Subset.refl]
  case mutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | box | bot
    | mutBorrowDeadRight | shrBorrowDeadRight
    | botBotValue | deadMutBorrowValue | deadShrBorrowValue
    | virtualMutLoanRight | fakeMutLoanRight | shrLoanRight
    | activatedResBorrow | activatedResLoan | resLoan
    | fakeMutLoanDeadLeft | shrLoanDeadLeft
    | activatedResBorrowLeft | activatedResLoanLeft =>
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
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hv hv' hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hs ih
    subst hv hv'
    simp only [Value.namespaceAtoms]
    intro a ha
    obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hv hv' hT hn hV hnone hlen hs ih
    subst hv hv'
    simp only [Value.namespaceAtoms]
    intro a ha
    obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hv hv' hT hn hV hlen hs ih
    subst hv hv'
    simp only [Value.namespaceAtoms]
    intro a ha
    obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hv hv' hlenτ hcompat hlen hs hT hα hn hex
      hσ htyped ih
    subst hv hv'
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
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 p c inner =>
          exact namespaceRead_prepend (.pinnedMutBorrow rfl rfl (.base rfl rfl))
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
      | cyclicResLoan vis ℓ Α_c β₀ β f fs inner =>
          exact namespaceRead_prepend (.cyclicResLoan rfl rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega)
              (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
          cases ov with
          | none => simp [Value.namespaceAtoms] at ha
          | some inner =>
              exact namespaceRead_prepend (.deadMutBorrow rfl rfl (.base rfl rfl))
                (ih (sizeOf inner) (by simp at hn; omega)
                  (by simpa only [Value.namespaceAtoms] using ha) rfl)
      | deadShrBorrow α τ₀ τ ov =>
          cases ov with
          | none => simp [Value.namespaceAtoms] at ha
          | some inner =>
              exact namespaceRead_prepend (.deadShrBorrow rfl rfl (.base rfl rfl))
                (ih (sizeOf inner) (by simp at hn; omega)
                  (by simpa only [Value.namespaceAtoms] using ha) rfl)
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
      | variants T c ts vs V =>
          simp only [Value.namespaceAtoms, List.mem_flatMap] at ha
          obtain ⟨inner, hm, ha⟩ := ha
          have hs := List.sizeOf_lt_of_mem hm
          obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
          exact namespaceRead_prepend
            (.fieldVariants rfl (by simpa only [he] using List.getElem?_eq_getElem hi)
              rfl (.base rfl rfl))
            (ih (sizeOf inner) (by simp at hn; omega) ha rfl)
      | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
          simp [Value.namespaceAtoms] at ha

private theorem Read.namespaceAtoms {v w : Value} {P : PathElems}
    (hr : Read v P w) : w.namespaceAtoms ⊆ v.namespaceAtoms := by
  induction hr with
  | base hp hw => subst_vars; exact List.Subset.refl _
  | var hv hp hi ih | derefBox hv hp hi ih | derefMutBorrow hv hp hi ih | pinnedMutBorrow hv hp hi ih
  | cyclicMutBorrow hv hp hi ih | virtualMutLoan hv hp hi ih
  | fakeMutLoan hv hp hi ih | bot hv hp hi ih | shrLoan hv hp hi ih
  | deadMutBorrow hv hp hi ih | deadShrBorrow hv hp hi ih
  | resLoan hv hp hi ih | activatedResLoan hv hp hi ih
  | activatedResBorrow hv hp hi ih | cyclicResLoan hv hp hi ih =>
      subst_vars
      simpa only [Value.namespaceAtoms] using ih
  | ifThenElse hv hp hi ih =>
      subst_vars
      simp only [Value.namespaceAtoms]
      intro a ha
      exact List.mem_cons_of_mem _ (ih ha)
  | fieldTuple hv hg hp hi ih | fieldAdt hv hg hp hi ih | fieldVariants hv hg hp hi ih =>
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
    {τ_f : BC.Ty} {τs : List BC.Ty} {v : Value}
    (hread : Read (.mutLoan vis ℓ α₀ α τ_f τs) P v) :
    P = [] := by
  cases hread with
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | base hpath _ => exact hpath
  | var hvalue _ _ => simp at hvalue
  | derefBox hvalue _ _ => simp at hvalue
  | derefMutBorrow hvalue _ _ => simp at hvalue
  | pinnedMutBorrow hvalue _ _ => simp at hvalue
  | virtualMutLoan hvalue _ _ => simp at hvalue
  | fakeMutLoan hvalue _ _ => simp at hvalue
  | bot hvalue _ _ => simp at hvalue
  | deadMutBorrow hvalue _ _ | deadShrBorrow hvalue _ _ => simp at hvalue
  | shrLoan hvalue _ _ => simp at hvalue
  | fieldTuple hvalue _ _ _ => simp at hvalue
  | fieldAdt hvalue _ _ _ => simp at hvalue
  | fieldVariants hvalue _ _ _ => simp at hvalue

  | cyclicMutBorrow hvalue _ _ => simp at hvalue
  | ifThenElse hvalue => cases hvalue
private theorem Read.mutLoan_paths_eq_of_comparable
    {v : Value} {P Q : PathElems} {vis vis' : Bool} {ℓ : LoanId}
    {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Ty}
    {τs τs' : List BC.Ty}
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
    {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Ty}
    {τs τs' : List BC.Ty}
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
    {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Ty} {v_c v'_c : Value}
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
    {τ_f : BC.Ty} {τs : List BC.Ty} {v : Value}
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
    {α α' : Option Lifetime} {τ_f τ'_f : BC.Ty}
    {τs τs' : List BC.Ty}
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
    {α α' : Option Lifetime} {τ_f τ'_f : BC.Ty}
    {τs τs' : List BC.Ty}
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
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c r : Value}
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
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c r : Value}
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
    {α α' : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty}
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
    {α α' : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty}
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
    {α β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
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

private theorem EnvSubtype.update {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {b : Binder} {v out : Value}
    (hget : Ω.bindings[i]? = some (b, v))
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet v out) :
    EnvSubtype D Δ Γ Ω (Ω.update i out) :=
  ⟨EnvSubtypeAux.update Ω.elems Ω.loanSet i b v out hget hsub
    (fun _ hp => Env.loanSet_subset_of_mem_bindings hp), rfl⟩

theorem Env.update_prefix_head
    (pre tail : List EnvElem) (U : Finset BC.LftConstraint)
    (b : Binder) (v out : Value) :
    (⟨pre ++ .binding b v :: tail, U⟩ : Env).update
        (Env.mk pre ∅).bindings.length out =
      ⟨pre ++ .binding b out :: tail, U⟩ := by
  unfold Env.update
  induction pre with
  | nil => simp [Env.updateElems, Env.bindings]
  | cons e rest ih =>
      cases e with
      | frame => simpa [Env.updateElems, Env.bindings] using ih
      | binding b0 w0 => simpa [Env.updateElems, Env.bindings] using ih

/-- Recover the checked per-binding retargets from the freshness-threaded chain. -/
theorem RetargetedBindings.forall₂ {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (Binder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target) :
    List.Forall₂ (BindingRetargets D Δ Γ Ω) source target := by
  induction h with
  | nil => exact .nil
  | cons hhead _ _ ih => exact .cons hhead ih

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
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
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
      hhead hsub htail ih =>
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
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (Binder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target) :
    ∀ {i : Nat} {sourceBinding : Binder × Value},
      source[i]? = some sourceBinding →
      ∃ (targetBinding : Binder × Value)
        (Λ' : Finset LoanId),
        target[i]? = some targetBinding ∧
        BindingRetargets D Δ Γ Ω sourceBinding targetBinding ∧
        Subtype D Δ (Env.hctx Γ Ω) ∅ Λ' sourceBinding.2 targetBinding.2 := by
  intro i sourceBinding hget
  induction h generalizing i sourceBinding with
  | nil =>
      simp at hget
  | @cons Λ sourceHead targetHead sourceTail targetTail
      hhead hsub htail ih =>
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
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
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
      hhead hsub htail ih =>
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
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead) :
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
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : RetargetedBindings D Δ Γ' Ω Ω.loanSet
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

/-- The bindings of a retargeting keep their unreserved reserved loans (`Value.ResKept`). -/
abbrev BindingsResKept (source target : List (Binder × Value)) : Prop :=
  List.Forall₂ (fun p p' => p.2.ResKept p'.2) source target

theorem BindingsResKept.refl : ∀ (l : List (Binder × Value)), BindingsResKept l l
  | [] => .nil
  | _ :: l => .cons (fun _ h => h) (BindingsResKept.refl l)

private theorem BindingsResKept.append {l₁ l₁' l₂ l₂' : List (Binder × Value)}
    (h₁ : BindingsResKept l₁ l₁') (h₂ : BindingsResKept l₂ l₂') :
    BindingsResKept (l₁ ++ l₂) (l₁' ++ l₂') := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem BindingsResKept.set {old out : Value} {b : Binder} :
    ∀ {l : List (Binder × Value)} {i : Nat}, l[i]? = some (b, old) → old.ResKept out →
      BindingsResKept l (l.set i (b, out))
  | [], _, h, _ => by simp at h
  | _ :: l, 0, h, hk => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact .cons hk (BindingsResKept.refl l)
  | _ :: _, i + 1, h, hk => .cons (fun _ h => h) (BindingsResKept.set (i := i) (by simpa using h) hk)

private theorem BindingsResKept.get {l l' : List (Binder × Value)} (h : BindingsResKept l l')
    {i : Nat} {p p' : Binder × Value} (hp : l[i]? = some p) (hp' : l'[i]? = some p') :
    p.2.ResKept p'.2 := by
  induction h generalizing i with
  | nil => simp at hp
  | cons hh _ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hp'
          subst hp hp'
          exact hh
      | succ i => exact ih (by simpa using hp) (by simpa using hp')

/-- The bindings outside the current frame are unchanged by a retargeting
    (`reports/bc3-hcs-design-v17.md` R2.2): no retargeting producer acts outside the current
    frame. -/
def Env.OuterBindingsKept (Ω Ω' : Env) : Prop :=
  ∀ (i : Nat) (b : Binder) (v v' : Value), Ω.curFrame.bindings.length ≤ i →
    Ω.bindings[i]? = some (b, v) → Ω'.bindings[i]? = some (b, v') → v' = v

/-- A retargeting of the current frame (`Env.withCurFrame`) keeps the outer bindings. -/
theorem Env.outerBindingsKept_withCurFrame {Ω : Env} {out : List (Binder × Value)}
    (hlen : out.length = Ω.curFrame.bindings.length) :
    Env.OuterBindingsKept Ω (Ω.withCurFrame out) := by
  intro i b v v' hi hsrc htgt
  rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hi] at hsrc
  rw [Env.bindings_withCurFrame, List.getElem?_append_right (by omega), hlen] at htgt
  rw [hsrc] at htgt
  cases htgt
  rfl

/-- The bindings of a retargeting keep the fields of their folded values with hidden lifetimes
    (`Value.FoldFieldsKept`). -/
abbrev BindingsFoldFieldsKept (source target : List (Binder × Value)) : Prop :=
  List.Forall₂ (fun p p' => p.2.FoldFieldsKept p'.2) source target

theorem BindingsFoldFieldsKept.refl : ∀ (l : List (Binder × Value)), BindingsFoldFieldsKept l l
  | [] => .nil
  | p :: l => .cons (Value.FoldFieldsKept.refl p.2) (BindingsFoldFieldsKept.refl l)

theorem BindingsFoldFieldsKept.set {old out : Value} {b : Binder} :
    ∀ {l : List (Binder × Value)} {i : Nat}, l[i]? = some (b, old) → old.FoldFieldsKept out →
      BindingsFoldFieldsKept l (l.set i (b, out))
  | [], _, h, _ => by simp at h
  | _ :: l, 0, h, hk => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact .cons hk (BindingsFoldFieldsKept.refl l)
  | p :: _, i + 1, h, hk =>
      .cons (Value.FoldFieldsKept.refl p.2)
        (BindingsFoldFieldsKept.set (i := i) (by simpa using h) hk)

theorem BindingsFoldFieldsKept.get {l l' : List (Binder × Value)}
    (h : BindingsFoldFieldsKept l l') {i : Nat} {p p' : Binder × Value} (hp : l[i]? = some p)
    (hp' : l'[i]? = some p') : p.2.FoldFieldsKept p'.2 := by
  induction h generalizing i with
  | nil => simp at hp
  | cons hh _ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hp'
          subst hp hp'
          exact hh
      | succ i => exact ih (by simpa using hp) (by simpa using hp')

private theorem retargetBindingsAux {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (pre suffix post : List (Binder × Value))
    (targets : List (String × BC.Ty))
    (Λ : Finset LoanId)
    (hD : D.WellFormed)
    (hΩΛ : Ω.loanSet ⊆ Λ)
    (hbindings : Ω.bindings = pre ++ suffix ++ post)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : List.Forall₂
      (fun p p' =>
        p.1 = p'.1 ∧ BC.Subtype D Δ.toBC Γ ∅ p.2 p'.2)
      (bindingsToBC suffix) targets)
    (hall : ∀ p ∈ targets, BC.Ty.ValidLifetimes Γ p.2) :
    ∃ out,
      RetargetedBindings D Δ Γ Ω Λ suffix out ∧
      bindingsToBC out = targets ∧ BindingsResKept suffix out ∧
      BindingsFoldFieldsKept suffix out ∧ BindingsViewKept (Env.hctx Γ Ω) suffix out := by
  induction suffix generalizing pre targets Λ with
  | nil =>
      simp only [bindingsToBC] at hbc
      cases hbc
      exact ⟨[], .nil, rfl, .nil, .nil, .nil⟩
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
      have hal_v : Value.AllValidLifetimes (Env.hctx Γ Ω) v :=
        hwf.allLive_read_hctx hread
      have hwt_v : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ v :=
        hwf.bindingsWf (b, v) (List.mem_of_getElem? hget)
      have hmut_v : v.MutLoanLinked D Δ (Env.hctx Γ Ω) :=
        hwt_v.mutLoanLinked (hD := hwf.declsWf)
      have hborrow_v : v.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hwf.mutBorrowLinked_hctx_of_envRead hread
      have hshared_v : v.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hwf.sharedBorrowLinked_hctx_of_envRead hread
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
          obtain ⟨out, hout, hto, hres, hff, hvk⟩ :=
            ih (pre ++ [(b, v)]) targets (Λ ∪ v.loanSet)
              (Finset.Subset.trans hΩΛ Finset.subset_union_left)
              hbindings_tail hbc_tail hall
          exact ⟨(b, v) :: out,
            .cons
              ⟨hb.symm, fun _ hforget => hforget, .refl rfl, hal_v, hwt_v,
                hmut_v, hborrow_v, hshared_v, Value.ACKept.refl _⟩ (.refl rfl) hout,
            by simpa [bindingsToBC, hb] using hto, .cons (fun _ h => h) hres,
            .cons (Value.FoldFieldsKept.refl v) hff, .cons (Value.ViewKept.refl _ v) hvk⟩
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
              have hal_target₀ : BC.Ty.ValidLifetimes Γ τ' :=
                hall (x, τ') (by simp)
              have hal_target : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) τ' :=
                BC.Ty.ValidLifetimes.monoLive
                  (fun a h => (Env.hctx_live_mem_iff Γ Ω a).mpr (Or.inl h)) hal_target₀
              have hhid : Env.HiddenWf Γ Ω := by
                simpa [Env.consAnonList] using hinv.hiddenWf
              have hnamed : (BC.Binder.named x, v) ∈ Ω.bindings := by
                rw [← hb]
                exact List.mem_of_getElem? hget
              have h₀ : ∀ a ∈ Ω.hidden, a ∉ v.toBC.lifetimes := by
                intro a ha hv
                have hm : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
                  Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hv⟩
                rw [hhid.2.2.1 x v hnamed] at hm
                simp at hm
              have h₁ : ∀ a ∈ Ω.hidden, a ∉ τ'.lifetimes := fun a ha ht =>
                hhid.not_live a ha (BC.Ty.lifetimes_allLive hal_target₀ a ht)
              have hc₀ : v.toBC.Closed := hwt_v.toBC_closed
              have hsubH : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v.toBC τ' :=
                BC.Subtype.hctx_hidden hD h₀ h₁ hwt_v.toBC hc₀
                  ((BorrowCheck.BC.Subtype.closed_iff hD hsub).mp hc₀) hsub
              obtain ⟨out, hsub_out, hto_out, hal_out,
                  hwt_out, hmut_out, hborrow_out, hshared_out, hres_out, hac_out, hff_out, hvk_out⟩ :=
                BorrowCheck.LLBCA.BC.Subtype.retargetValueResFfkVk
                  hsubH (Ω := Ω)
                  rfl hal_v hwt_v hborrow_v hshared_v
                  (Finset.Subset.trans hread.loanSet_subset hΩΛ)
                  hal_target hD (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
                    (Or.inr (List.mem_flatMap.mpr ⟨_, hnamed, hη⟩)))
                  (hhid.2.2.2 _ _ hnamed).anchorsDead
              have hsub_base : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet v out :=
                hsub_out.narrowLoans hΩΛ
              have hbindings_tail :
                  Ω.bindings = (pre ++ [(b, v)]) ++ tail ++ post := by
                simpa [List.append_assoc] using hbindings
              have hall_tail : ∀ p ∈ targets,
                  BC.Ty.ValidLifetimes Γ p.2 := by
                intro p hp
                exact hall p (by simp [hp])
              obtain ⟨out_tail, hout_tail, hto_tail, hres_tail, hff_tail, hvk_tail⟩ :=
                ih (pre ++ [(b, v)]) targets
                  (Λ ∪ out.loanSet)
                  (Finset.Subset.trans hΩΛ
                    Finset.subset_union_left)
                  hbindings_tail htail hall_tail
              exact ⟨(b, out) :: out_tail,
                .cons
                  ⟨hb.symm, (by simp), hsub_base, hal_out, hwt_out,
                    hmut_out, hborrow_out, hshared_out, hac_out⟩
                  hsub_out hout_tail,
                by
                  simp only [bindingsToBC, List.filterMap_cons, hb]
                  change (x, out.toBC) :: bindingsToBC out_tail =
                    (x, τ') :: targets
                  rw [hto_out, hto_tail], .cons hres_out hres_tail, .cons hff_out hff_tail,
                .cons hvk_out hvk_tail⟩

/-- The bindings past the first `Frame` are invisible to BC, so a retargeting of
    the whole environment must carry them through *unchanged*. This is exactly
    that identity retargeting: every obligation of `BindingRetargets` is
    discharged reflexively, and the well-formedness obligations come from the
    simulation invariant, as in the anonymous branch of `retargetBindingsAux`. -/
private theorem retargetBindingsIdAux {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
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
      have hal_v : Value.AllValidLifetimes (Env.hctx Γ Ω) v :=
        hwf.allLive_read_hctx hread
      have hwt_v : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ v :=
        hwf.bindingsWf (b, v) (List.mem_of_getElem? hget)
      have hmut_v : v.MutLoanLinked D Δ (Env.hctx Γ Ω) :=
        hwt_v.mutLoanLinked (hD := hwf.declsWf)
      have hborrow_v : v.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hwf.mutBorrowLinked_hctx_of_envRead hread
      have hshared_v : v.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hwf.sharedBorrowLinked_hctx_of_envRead hread
      have hbindings_tail : Ω.bindings = (pre ++ [(b, v)]) ++ tail := by
        simpa [List.append_assoc] using hbindings
      intro Λ
      exact .cons
        ⟨rfl, fun _ hforget => hforget, .refl rfl, hal_v, hwt_v,
          hmut_v, hborrow_v, hshared_v, Value.ACKept.refl _⟩
        (.refl rfl) (ih (pre ++ [(b, v)]) hbindings_tail _)

/-- Concatenating two retargetings. The loan set threaded through the second one
    is the set accumulated by the first, which is why it is required at every
    loan set. -/
private theorem RetargetedBindings.append {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Λ : Finset LoanId}
    {source target source' target' : List (Binder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target)
    (h' : ∀ Λ' : Finset LoanId,
      RetargetedBindings D Δ Γ Ω Λ' source' target') :
    RetargetedBindings D Δ Γ Ω Λ (source ++ source') (target ++ target') := by
  induction h with
  | nil => exact h' _
  | cons hhead hsub _ ih => exact .cons hhead hsub ih

/-- Validity in two contexts gives validity in any context where the lifetimes live in
    both are live. -/
private theorem Value.AllValidLifetimes.inter {Γ₁ Γ₂ Γ₃ : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ₁ α → BC.LftLive Γ₂ α → BC.LftLive Γ₃ α)
    {v : Value} (h₁ : Value.AllValidLifetimes Γ₁ v) (h₂ : Value.AllValidLifetimes Γ₂ v) :
    Value.AllValidLifetimes Γ₃ v := by
  have hb : ∀ {τ : BC.Ty}, τ.ValidLifetimes Γ₁ → τ.ValidLifetimes Γ₂ →
      τ.ValidLifetimes Γ₃ := fun {τ} h h' =>
    BC.Ty.ValidLifetimes.mono_on h
      (fun α hm hα => hlive α hα (BC.Ty.ValidLifetimes.live_of_mem τ h' hm))
  have hbs : ∀ {τs : List BC.Ty}, (∀ τ ∈ τs, τ.ValidLifetimes Γ₁) →
      (∀ τ ∈ τs, τ.ValidLifetimes Γ₂) → ∀ τ ∈ τs, τ.ValidLifetimes Γ₃ :=
    fun h h' τ hτ => hb (h τ hτ) (h' τ hτ)
  have ho : ∀ {a : Option Lifetime}, BC.LftValid Γ₁ a → BC.LftValid Γ₂ a →
      BC.LftValid Γ₃ a := by
    rintro (_ | a) h h'
    · exact Or.inl rfl
    · exact BC.LftValid_some.mpr (hlive a (BC.LftValid_some.mp h) (BC.LftValid_some.mp h'))
  have hos : ∀ {Α : BC.LftSet}, (∀ γ ∈ Α, BC.LftValid Γ₁ γ) →
      (∀ γ ∈ Α, BC.LftValid Γ₂ γ) → ∀ γ ∈ Α, BC.LftValid Γ₃ γ :=
    fun h h' γ hγ => ho (h γ hγ) (h' γ hγ)
  have key : ∀ n v, sizeOf v < n → Value.AllValidLifetimes Γ₁ v →
      Value.AllValidLifetimes Γ₂ v → Value.AllValidLifetimes Γ₃ v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize h h'
        have hvals : ∀ vs : List Value, sizeOf vs < n → Values.AllValidLifetimes Γ₁ vs →
            Values.AllValidLifetimes Γ₂ vs → Values.AllValidLifetimes Γ₃ vs := by
          intro vs
          induction vs with
          | nil => intro _ _ _; trivial
          | cons w ws ihTail =>
              intro hs hw hw'
              exact ⟨ih w (by simp at hs; omega) hw.1 hw'.1,
                ihTail (by simp at hs ⊢; omega) hw.2 hw'.2⟩
        cases v with
        | lit => trivial
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih v (by simp at hsize; omega) h.1 h'.1, hb h.2.1 h'.2.1, hb h.2.2 h'.2.2⟩
        | var name v => exact ih v (by simp at hsize; omega) h h'
        | tuple vs => exact hvals vs (by simp at hsize; omega) h h'
        | mutLoan vis ℓ α₀ α τ_f τs =>
            exact ⟨hlive _ h.1 h'.1, hlive _ h.2.1 h'.2.1, hb h.2.2.1 h'.2.2.1,
              hbs h.2.2.2 h'.2.2.2⟩
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            exact ⟨hlive _ h.1 h'.1, ho h.2.1 h'.2.1, hb h.2.2.1 h'.2.2.1,
              hb h.2.2.2.1 h'.2.2.2.1, ih v (by simp at hsize; omega) h.2.2.2.2 h'.2.2.2.2⟩
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
            cases o with
            | none =>
                exact ⟨ho h.1 h'.1, hb h.2.1 h'.2.1, hb h.2.2.1 h'.2.2.1,
                  hb h.2.2.2.1 h'.2.2.2.1, hb h.2.2.2.2 h'.2.2.2.2⟩
            | some w =>
                exact ⟨ho h.1 h'.1, hb h.2.1 h'.2.1, hb h.2.2.1 h'.2.2.1,
                  hb h.2.2.2.1 h'.2.2.2.1, hb h.2.2.2.2.1 h'.2.2.2.2.1,
                  ih w (by simp at hsize; omega) h.2.2.2.2.2 h'.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            exact ⟨ho h.1 h'.1, hos h.2.1 h'.2.1, hb h.2.2.1 h'.2.2.1, hbs h.2.2.2 h'.2.2.2⟩
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            exact ⟨ho h.1 h'.1, hos h.2.1 h'.2.1, hb h.2.2.1 h'.2.2.1,
              hb h.2.2.2.1 h'.2.2.2.1, hb h.2.2.2.2.1 h'.2.2.2.2.1,
              hb h.2.2.2.2.2.1 h'.2.2.2.2.2.1,
              ih v (by simp at hsize; omega) h.2.2.2.2.2.2 h'.2.2.2.2.2.2⟩
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
            exact ⟨hlive _ h.1 h'.1, ho h.2.1 h'.2.1, hb h.2.2.1 h'.2.2.1,
              hb h.2.2.2.1 h'.2.2.2.1, hb h.2.2.2.2.1 h'.2.2.2.2.1,
              ih v (by simp at hsize; omega) h.2.2.2.2.2 h'.2.2.2.2.2⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            exact ⟨hlive _ h.1 h'.1, hlive _ h.2.1 h'.2.1,
              ih v (by simp at hsize; omega) h.2.2.1 h'.2.2.1, hb h.2.2.2.1 h'.2.2.2.1,
              hbs h.2.2.2.2 h'.2.2.2.2⟩
        | fakeMutLoan α v => exact ⟨ho h.1 h'.1, ih v (by simp at hsize; omega) h.2 h'.2⟩
        | shrLoan vis ℓ α v => exact ⟨ho h.1 h'.1, ih v (by simp at hsize; omega) h.2 h'.2⟩
        | shrBorrow ℓ α₀ τ₀ α τ =>
            exact ⟨hlive _ h.1 h'.1, hb h.2.1 h'.2.1, ho h.2.2.1 h'.2.2.1, hb h.2.2.2 h'.2.2.2⟩
        | deadShrBorrow α τ₀ τ o =>
            cases o with
            | none => exact ⟨ho h.1 h'.1, hb h.2.1 h'.2.1, hb h.2.2 h'.2.2⟩
            | some w =>
                exact ⟨ho h.1 h'.1, hb h.2.1 h'.2.1, hb h.2.2.1 h'.2.2.1,
                  ih w (by simp at hsize; omega) h.2.2.2 h'.2.2.2⟩
        | box v => exact ih v (by simp at hsize; omega) h h'
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
            exact ⟨hlive _ h.1 h'.1, ho h.2.1 h'.2.1, hlive _ h.2.2.1 h'.2.2.1,
              ho h.2.2.2.1 h'.2.2.2.1, ih v_c (by simp at hsize; omega) h.2.2.2.2.1 h'.2.2.2.2.1,
              hb h.2.2.2.2.2.1 h'.2.2.2.2.2.1, hb h.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.1,
              hbs h.2.2.2.2.2.2.2 h'.2.2.2.2.2.2.2⟩
        | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
            exact ⟨hlive _ h.1 h'.1, hlive _ h.2.1 h'.2.1, hlive _ h.2.2.1 h'.2.2.1,
              ho h.2.2.2.1 h'.2.2.2.1, hb h.2.2.2.2.1 h'.2.2.2.2.1,
              hb h.2.2.2.2.2.1 h'.2.2.2.2.2.1, hb h.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.1,
              hbs h.2.2.2.2.2.2.2 h'.2.2.2.2.2.2.2⟩
        | activatedResLoan α τ_p τ_c β τ_f v_l =>
            exact ⟨ho h.1 h'.1, ho h.2.1 h'.2.1,
              ih v_l (by simp at hsize; omega) h.2.2.1 h'.2.2.1, hb h.2.2.2.1 h'.2.2.2.1,
              hb h.2.2.2.2.1 h'.2.2.2.2.1, hb h.2.2.2.2.2 h'.2.2.2.2.2⟩
        | activatedResBorrow α τ_p β τ_f v_b =>
            exact ⟨ho h.1 h'.1, ho h.2.1 h'.2.1,
              ih v_b (by simp at hsize; omega) h.2.2.1 h'.2.2.1, hb h.2.2.2.1 h'.2.2.2.1,
              hb h.2.2.2.2 h'.2.2.2.2⟩
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
            exact ⟨hlive _ h.1 h'.1, hlive _ h.2.1 h'.2.1, hos h.2.2.1 h'.2.2.1,
              ih v_c (by simp at hsize; omega) h.2.2.2.1 h'.2.2.2.1,
              hb h.2.2.2.2.1 h'.2.2.2.2.1, hbs h.2.2.2.2.2 h'.2.2.2.2.2⟩
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            exact ⟨hlive _ h.1 h'.1, ho h.2.1 h'.2.1, hos h.2.2.1 h'.2.2.1,
              hb h.2.2.2.1 h'.2.2.2.1, hb h.2.2.2.2.1 h'.2.2.2.2.1,
              hb h.2.2.2.2.2.1 h'.2.2.2.2.2.1, hbs h.2.2.2.2.2.2 h'.2.2.2.2.2.2⟩
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v => exact ih v (by simp at hsize; omega) h h'
        | fnPtr f τs τ_fn τ_fn_0 =>
            exact ⟨hbs h.1 h'.1, hb h.2.1 h'.2.1, hb h.2.2 h'.2.2⟩
        | adt T n? cns αs τs vs ηs ζ φ =>
            cases αs with
            | none =>
                exact ⟨ho h.1 h'.1, hvals vs (by simp at hsize ⊢; omega) h.2 h'.2⟩
            | some αs =>
                exact ⟨fun α hα => ho (h.1 α hα) (h'.1 α hα), hbs h.2.1 h'.2.1,
                  hb h.2.2.1 h'.2.2.1, ho h.2.2.2.1 h'.2.2.2.1,
                  hvals vs (by simp at hsize ⊢; omega) h.2.2.2.2 h'.2.2.2.2⟩
        | variants T n τs vs V =>
            exact ⟨hvals vs (by simp at hsize ⊢; omega) h.1 h'.1, hb h.2 h'.2⟩
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h₁ h₂

/-- An outer-frame value frozen up to `X` and valid in `Γ ∪ {Y, ∅}` is frozen up to `Y`, when
    the names of `X` are not live in `Γ`. -/
private theorem Value.FrozenLifetimesH.shrink {Γ : BC.LftCtx} {X Y : List Lifetime} {v : Value}
    (hX : ∀ x ∈ X, x ∉ Γ.live) (h : Value.FrozenLifetimesH Γ X v)
    (hval : Value.AllValidLifetimes (Γ.extend Y []) v) : Value.FrozenLifetimesH Γ Y v := by
  have hval' := Value.AllValidLifetimes.eraseCyclicSets
    (Value.AllValidLifetimes.eraseHidden hval)
  refine Value.AllValidLifetimes.inter (fun α h₁ h₂ => ?_) h hval'
  rcases (BC.LftCtx.extend_nil_live _ X α).1 h₁ with hf | hx
  · exact (BC.LftCtx.extend_nil_live _ Y α).2 (Or.inl hf)
  · rcases (BC.LftCtx.extend_nil_live Γ Y α).1 h₂ with hΓ | hy
    · exact absurd hΓ (hX α hx)
    · exact (BC.LftCtx.extend_nil_live _ Y α).2 (Or.inr hy)

/-- **Outer frames across a step that may drop hidden lifetimes**: the outer frames of the
    target are outer frames of the source, and none of the dropped names occurs in the
    target. -/
theorem Env.OuterFramesFrozen.shrink {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFramesFrozen Γ Ω)
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings) :
    Env.OuterFramesFrozen Γ Ω' :=
  h.of_outFrames hout

/-- The named BC views of a current-frame retargeting avoid the hidden lifetimes: the new
    views are valid in `Γ`, and the outer frames are kept. -/
private theorem Env.withCurFrame_namedView {Γ : BC.LftCtx} {Ω : Env}
    {out : List (Binder × Value)} (hhw : Env.HiddenWf Γ Ω)
    (hall : ∀ p ∈ bindingsToBC out, BC.Ty.ValidLifetimes Γ p.2) :
    ∀ x v', (BC.Binder.named x, v') ∈ (Ω.withCurFrame out).bindings →
      ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden := by
  intro x v' hmem a ha hh
  rw [Env.bindings_withCurFrame] at hmem
  rcases List.mem_append.mp hmem with hm | hm
  · have hbc : (x, v'.toBC) ∈ bindingsToBC out := by
      unfold bindingsToBC
      exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩
    exact hhw.not_live a hh (BC.Ty.lifetimes_allLive (hall _ hbc) a ha)
  · have hm' : (BC.Binder.named x, v') ∈ Ω.bindings := by
      rw [Ω.bindings_eq_curFrame_append]
      exact List.mem_append_right _ hm
    have hin : a ∈ Ω.hidden.toFinset ∩ v'.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, ha⟩
    rw [hhw.2.2.1 x v' hm'] at hin
    simp at hin

/-- The named BC views after replacing one binding avoid the hidden lifetimes when the new
    value's view does. -/
theorem Env.update_namedView {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder} {v w : Value}
    (hhw : Env.HiddenWf Γ Ω) (hget : Ω.bindings[i]? = some (b, v))
    (hw : ∀ a ∈ w.toBC.lifetimes, a ∉ Ω.hidden) :
    ∀ x v', (BC.Binder.named x, v') ∈ (Ω.update i w).bindings →
      ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden := by
  intro x v' hmem a ha hh
  rw [Env.bindings_update Ω i w hget] at hmem
  rcases List.mem_or_eq_of_mem_set hmem with hm | heq
  · have hin : a ∈ Ω.hidden.toFinset ∩ v'.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, ha⟩
    rw [hhw.2.2.1 x v' hm] at hin
    simp at hin
  · obtain ⟨-, rfl⟩ := Prod.mk.inj heq
    exact hw a ha hh

private theorem Env.exists_retargeted_withCurFrame {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.ValidLifetimes Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ out : List (Binder × Value),
      RetargetedBindings D Δ Γ Ω Ω.loanSet
        Ω.bindings (Ω.withCurFrame out).bindings ∧
      Ω.frames = (Ω.withCurFrame out).frames ∧
      (Ω.withCurFrame out).toBC = Ω_r' ∧
      (∀ x v', (BC.Binder.named x, v') ∈ (Ω.withCurFrame out).outFrames.bindings →
        ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
          v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts) ∧
      (∀ x v', (BC.Binder.named x, v') ∈ (Ω.withCurFrame out).bindings →
        ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden) ∧
      (Ω.withCurFrame out).curFrame.bindings.length = Ω.curFrame.bindings.length ∧
      BindingsResKept Ω.bindings (Ω.withCurFrame out).bindings ∧
      Env.OuterBindingsKept Ω (Ω.withCurFrame out) ∧
      BindingsFoldFieldsKept Ω.bindings (Ω.withCurFrame out).bindings ∧
      BindingsViewKept (Env.hctx Γ Ω) Ω.bindings (Ω.withCurFrame out).bindings := by
  cases Ω_r' with
  | mk targets =>
      rw [BC.Env.Subtype.iff_forall₂] at hsub
      change List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧ BC.Subtype D Δ.toBC Γ ∅ p.2 p'.2)
        (bindingsToBC Ω.curFrame.bindings) targets at hsub
      obtain ⟨out, hout, hto, hres, hff, hvk⟩ :=
        retargetBindingsAux [] Ω.curFrame.bindings
          Ω.afterCurFrame.bindings targets Ω.loanSet hD
          Finset.Subset.rfl
          (by simpa using Ω.bindings_eq_curFrame_append) hinv hsub (fun p hp => hall p.1 p.2 hp)
      have hret : RetargetedBindings D Δ Γ Ω Ω.loanSet
          Ω.bindings (Ω.withCurFrame out).bindings := by
        rw [Env.bindings_withCurFrame, Ω.bindings_eq_curFrame_append]
        exact hout.append (retargetBindingsIdAux Ω.curFrame.bindings
          Ω.afterCurFrame.bindings Ω.bindings_eq_curFrame_append hinv)
      have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
      refine ⟨out, hret, ?_, ?_, fun x v' hm => ⟨v', by
        rwa [Env.outFrames_bindings_withCurFrame] at hm, subset_rfl⟩,
        Env.withCurFrame_namedView hhw (fun p hp => hall p.1 p.2 (hto ▸ hp)), ?_, ?_,
        Env.outerBindingsKept_withCurFrame hout.forall₂.length_eq.symm, ?_, ?_⟩
      · exact (Env.frames_withCurFrame Ω out
          hout.forall₂.length_eq.symm).symm
      · unfold Env.toBC
        rw [Env.curFrame_bindings_withCurFrame]
        exact congrArg BC.Env.mk hto
      · rw [Env.curFrame_bindings_withCurFrame]
        exact hout.forall₂.length_eq.symm
      · rw [Env.bindings_withCurFrame, Ω.bindings_eq_curFrame_append]
        exact hres.append (BindingsResKept.refl _)
      · rw [Env.bindings_withCurFrame, Ω.bindings_eq_curFrame_append]
        exact List.rel_append hff (BindingsFoldFieldsKept.refl _)
      · rw [Env.bindings_withCurFrame, Ω.bindings_eq_curFrame_append]
        exact List.rel_append hvk (BindingsViewKept.refl _ _)

private theorem Env.exists_retargeted {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.ValidLifetimes Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω' : Env,
      RetargetedBindings D Δ Γ Ω Ω.loanSet
        Ω.bindings Ω'.bindings ∧
      Ω.frames = Ω'.frames ∧
      Ω'.toBC = Ω_r' ∧
      (∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
        ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
          v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts) ∧
      (∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
        ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden) ∧
      Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  obtain ⟨out, hr, hf, ht, ho, hv, hc, -⟩ :=
    Env.exists_retargeted_withCurFrame hinv hsub hall hD
  exact ⟨Ω.withCurFrame out, hr, hf, ht, ho, hv, hc⟩

/-- The retargeting relates `Ω` and `Ω'` element by element. `EnvSubtypeAux`
    threads the loans of the *targets* produced so far, and `RetargetedBindings`
    accumulates exactly that same set at its `cons`, so the derivation carries
    precisely what the accumulated form demands; the frame shapes must agree for
    a binding to face a binding and a `Frame` a `Frame`. -/
private theorem RetargetedBindings.envSubtypeAux {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} :
    ∀ (el el' : List EnvElem) (Λ : Finset LoanId),
      (Env.mk el ∅).frames = (Env.mk el' ∅).frames →
      RetargetedBindings D Δ Γ Ω Λ (Env.mk el ∅).bindings (Env.mk el' ∅).bindings →
      EnvSubtypeAux D Δ (Env.hctx Γ Ω) Λ el el' := by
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
                  | cons hhead hsub htail =>
                      exact ⟨hhead.1, hsub, ih rest' (Λ ∪ v'.loanSet)
                        hframes htail⟩

/-- A retargeting bundle is an `EnvSubtype`, hence a `Reorg-Subtype` step. -/
theorem RetargetedBindings.envSubtype {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (hframes : Ω.frames = Ω'.frames)
    (h : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    EnvSubtype D Δ Γ Ω Ω' :=
  ⟨RetargetedBindings.envSubtypeAux Ω.elems Ω'.elems Ω.loanSet hframes h, hu⟩

private theorem BindingRetargets.bindingsWf {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {source targets : List (Binder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets) :
    ∀ p ∈ targets, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ := by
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
    {Γ : BC.LftCtx} {Ω : Env}
    {source targets : List (Binder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets) :
    ∀ p ∈ targets, Value.AllValidLifetimes (Env.hctx Γ Ω) p.2 := by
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

/-- The bindings of a retargeting target come from bindings of its source. -/
private theorem BindingRetargets.source_of_mem {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {sources targets : List (Binder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) sources targets) :
    ∀ p' ∈ targets, ∃ p ∈ sources, BindingRetargets D Δ Γ Ω p p' := by
  induction h with
  | nil =>
      intro p hp
      simp at hp
  | cons hhead _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · subst p
        exact ⟨_, List.mem_cons_self, hhead⟩
      · obtain ⟨q, hq, hr⟩ := ih p hp
        exact ⟨q, List.mem_cons_of_mem _ hq, hr⟩

/-- A retargeting keeps the hidden lists of the bindings (`Subtype.hidden_eq`). -/
private theorem BindingRetargets.hidden_flatMap {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {sources targets : List (Binder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) sources targets) :
    targets.flatMap (fun p => p.2.hidden) = sources.flatMap (fun p => p.2.hidden) := by
  induction h with
  | nil => rfl
  | cons hhead _ ih => simp only [List.flatMap_cons, ih, hhead.2.2.1.hidden_eq]

/-- A retargeting keeps the hidden lifetimes. -/
theorem RetargetedBindings.hidden_eq {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings) : Ω'.hidden = Ω.hidden := by
  unfold Env.hidden
  exact BindingRetargets.hidden_flatMap h.forall₂

/-- A retargeting keeps the anchor pairs of the bindings (`Subtype.anchorList_eq`). -/
private theorem BindingRetargets.anchors_flatMap {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {sources targets : List (Binder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) sources targets) :
    targets.flatMap (fun p => p.2.anchorList) = sources.flatMap (fun p => p.2.anchorList) := by
  induction h with
  | nil => rfl
  | cons hhead _ ih => simp only [List.flatMap_cons, ih, hhead.2.2.1.anchorList_eq]

/-- A retargeting keeps the anchor pairs. -/
theorem RetargetedBindings.anchors_eq {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {Λ : Finset LoanId} (h : RetargetedBindings D Δ Γ Ω Λ Ω.bindings Ω'.bindings) :
    Ω'.anchors = Ω.anchors := by
  have e : ∀ Ω : Env, Ω.anchors = Ω.bindings.flatMap (fun p => p.2.anchorList) := fun Ω => by
    simp only [Env.anchors, Env.folds, List.flatMap_assoc, Value.anchorList]
  rw [e, e]
  exact BindingRetargets.anchors_flatMap h.forall₂

/-- A retargeting keeps `Env.hctx Γ Ω`: it keeps the hidden lifetimes and the anchor pairs. -/
theorem RetargetedBindings.hctx_eq {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.hctx Γ Ω' = Env.hctx Γ Ω :=
  id (Env.hctx_congr (fun a => by rw [h.hidden_eq]) (fun p => by rw [h.anchors_eq]) hu)

/-- Environment subtyping (`Reorg-Subtype`, and the retargetings that reuse it) keeps the
    hidden lifetimes: Subtype-Adt keeps `η⃗` and every other rule keeps or moves its content
    (`Subtype.hidden_eq`). Hence the target is valid, and it satisfies `hidden_wf` as soon as
    its named BC views avoid the hidden lifetimes (`hview`, from the BC side of the step). -/
theorem RetargetedBindings.hiddenWf_selfref {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hhid : Env.HiddenWf Γ Ω)
    (h : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings) :
    (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) ∧ Env.AllValidLifetimes Γ Ω' ∧
      ((∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
          ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden) →
        Env.HiddenWf Γ Ω') := by
  have hpw := h.forall₂
  have heq : Ω'.hidden = Ω.hidden := by
    unfold Env.hidden
    exact BindingRetargets.hidden_flatMap hpw
  refine ⟨fun a ha => heq ▸ ha, ?_, fun hview => ?_⟩
  · unfold Env.AllValidLifetimes
    intro p hp
    rw [Value.AllValidLifetimes.hctx_iff, heq]
    exact Value.AllValidLifetimes.hctx_iff.mp (BindingRetargets.allValidLifetimes hpw p hp)
  · refine ⟨heq ▸ hhid.1, heq ▸ hhid.2.1, fun x v' hmem => ?_, fun b v' hmem => ?_⟩
    · rw [heq]
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨hah, hav⟩ := Finset.mem_inter.mp ha
      exact hview x v' hmem a hav (List.mem_toFinset.mp hah)
    · obtain ⟨⟨b₀, v⟩, hmem₀, hr⟩ := BindingRetargets.source_of_mem hpw _ hmem
      exact hr.2.2.1.anchorsHidden (hhid.2.2.2 b₀ v hmem₀)

private theorem BindingRetargets.anonDroppable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env}
    {source targets : List (Binder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets)
    (hdrop : ∀ {b : Binder} {v : Value},
      (b, v) ∈ source → b = .anon →
      Forgettable D Δ (Env.hctx Γ Ω) ∅ false v) :
    ∀ {b : Binder} {v : Value},
      (b, v) ∈ targets → b = .anon →
      Forgettable D Δ (Env.hctx Γ Ω) ∅ false v := by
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
    {Γ : BC.LftCtx} {Ω : Env}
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
    {Γ : BC.LftCtx} {Ω : Env}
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

private theorem BindingRetargets.reservedRecordsRel {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings) :
    Env.ReservedRecordsRel D Δ (Env.hctx Γ Ω) Ω Ω' := by
  have key : ∀ {xs ys : List (Binder × Value)},
      List.Forall₂ (BindingRetargets D Δ Γ Ω) xs ys → ∀ i : Nat,
      Option.Rel (fun v w : Value => List.Forall₂ (ReservedRecord.Rel D Δ (Env.hctx Γ Ω))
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

/-- Round m418B: **a retargeting keeps `rb_hidden_eq`** (every reserved borrow's initial
    lifetimes, `BindingRetargets.reservedRecordsRel`, and the hidden lifetimes). -/
theorem RetargetedBindings.rbHiddenEq_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hrb : Env.RbHiddenEq Ω) : Env.RbHiddenEq Ω' :=
  hrb.ofReservedRel (BindingRetargets.reservedRecordsRel h.forall₂) fun a ha => by
    rwa [RetargetedBindings.hidden_eq h] at ha

private theorem BindingRetargets.envRead_mutLoan_target (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ true)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ (π' : Path) (vis' : Bool) (β : Lifetime) (τs' : List BC.Ty),
      EnvRead Ω' π' (.mutLoan vis' ℓ α₀ β τ_f τs') ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftLe (Env.hctx Γ Ω) (some α) (some β) ∧
      ∃ Α' : BC.LftSet,
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' (latestFuture τ_f τs)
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
            hwfΩ sourceBinding (List.mem_of_getElem? hsourceGet)) (Env.hiddenLive_of_lookup_hctx hlook _)
          hinner
      exact ⟨⟨π.pos, Q'⟩, vis', β, τs',
        EnvRead.base htargetLook htarget, rfl,
        hbranches, hle, hsub⟩

private theorem BindingRetargets.envRead_mutLoan_origin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ true)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {vis' : Bool} {ℓ : LoanId} {α₀ β : Lifetime}
    {τ_f : BC.Ty} {τs' : List BC.Ty}
    (hread : EnvRead Ω' π (.mutLoan vis' ℓ α₀ β τ_f τs')) :
    ∃ (π₀ : Path) (vis : Bool) (α : Lifetime) (τs : List BC.Ty),
      EnvRead Ω π₀ (.mutLoan vis ℓ α₀ α τ_f τs) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe (Env.hctx Γ Ω) (some α) (some β) ∧
      ∃ Α' : BC.LftSet,
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' (latestFuture τ_f τs)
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
          (hwfΩ sourceBinding (List.mem_of_getElem? hsourceGet))
          (Env.hiddenLive_of_lookup_hctx hsourceLook _) hinner
      exact ⟨⟨π.pos, Q₀⟩, vis, α, τs,
        EnvRead.base hsourceLook hsource, rfl,
        hbranches, hle, hsub⟩

private theorem BindingRetargets.envRead_mutBorrow_target (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ true)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (π' : Path) (β : Option Lifetime)
      (τ'_p : BC.Ty) (v'_c : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c) ∧
      π'.pos = π.pos ∧
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftGe (Env.hctx Γ Ω) α β ∧ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_p τ_p ∧
      SubtypeSteps D Δ (Env.hctx Γ Ω) v_c v'_c := by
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
            hwfΩ sourceBinding (List.mem_of_getElem? hsourceGet)) (Env.hiddenLive_of_lookup_hctx hlook _)
          hinner
      have hbranches :=
        PathElems.branches_eq_of_borrowTrace_eq htrace
      exact ⟨⟨π.pos, Q'⟩, β, τ'_p, v'_c,
        EnvRead.base htargetLook htarget, rfl,
        htrace, hbranches, hle, hsub, hsteps⟩

private theorem BindingRetargets.envRead_mutBorrow_origin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (π₀ : Path) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Ty) (w_c : Value),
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

private theorem BindingRetargets.envRead_pinnedMutBorrow_target {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c)) :
    ∃ (π' : Path) (β'_c : Option Lifetime) (τ'_p τ'_c : BC.Ty) (v'_c : Value),
      EnvRead Ω' π' (.pinnedMutBorrow ℓ α₀ β'_c τ_p_0 τ'_p τ'_c v'_c) ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_p τ_p := by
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
      obtain ⟨Q', β'_c, τ'_p, τ'_c, v'_c, htarget, _, hsub⟩ :=
        hrel.2.2.1.pinnedMutBorrowTargets.read hinner
      exact ⟨⟨π.pos, Q'⟩, β'_c, τ'_p, τ'_c, v'_c, EnvRead.base htargetLook htarget, hsub⟩

private theorem BindingRetargets.envRead_pinnedMutBorrow_origin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c)) :
    ∃ (π₀ : Path) (β₀ : Lifetime) (β'_c : Option Lifetime) (σ_p σ_c : BC.Ty) (w_c : Value),
      EnvRead Ω π₀ (.pinnedMutBorrow ℓ β₀ β'_c τ_p_0 σ_p σ_c w_c) ∧
      π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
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
      obtain ⟨Q₀, β₀, β'_c, σ_p, σ_c, w_c, hsource, htrace⟩ :=
        hrel.2.2.1.pinnedMutBorrowOrigin hinner
      exact ⟨⟨π.pos, Q₀⟩, β₀, β'_c, σ_p, σ_c, w_c, EnvRead.base hsourceLook hsource, rfl, htrace⟩

/-- The target of a pinned mutable borrow, at the same position and borrow trace, with its
    promised view and the BC image of its content below the source ones. -/
private theorem BindingRetargets.envRead_pinnedMutBorrow_targetC {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c)) :
    ∃ (π' : Path) (β'_c : Option Lifetime) (τ'_p τ'_c : BC.Ty) (v'_c : Value),
      EnvRead Ω' π' (.pinnedMutBorrow ℓ α₀ β'_c τ_p_0 τ'_p τ'_c v'_c) ∧
      π'.pos = π.pos ∧
      PathElems.borrowTrace π'.projs = PathElems.borrowTrace π.projs ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_p τ_p ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v'_c.toBC v_c.toBC := by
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
      obtain ⟨Q', β'_c, τ'_p, τ'_c, v'_c, htarget, htrace, hsubp, hsubc⟩ :=
        hrel.2.2.1.pinnedMutBorrowTargets.readC hinner
      exact ⟨⟨π.pos, Q'⟩, β'_c, τ'_p, τ'_c, v'_c, EnvRead.base htargetLook htarget, rfl, htrace,
        hsubp, hsubc⟩

/-- **`pinned_links` is transported along a retargeting**: a pinned mutable borrow of the target
    is the target of its origin (same position and borrow trace), whose promised view and
    content only go down, and the loan of the origin keeps its base future type. -/
theorem RetargetedBindings.pinnedLinks (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hpl : Env.PinnedLinks D Δ Γ Ω)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) : Env.PinnedLinks D Δ Γ Ω' := by
  have h := hbindings.forall₂
  apply Env.PinnedLinksAt.toPinnedLinks_hctx
  rw [hbindings.hctx_eq hU]
  refine hpl.at_hctx.transport ?_ ?_
  · intro π ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
    obtain ⟨π₀, β₀, β₀_c, σ_p, σ_c, w_c, hr₀, hpos₀, htrace₀⟩ :=
      BindingRetargets.envRead_pinnedMutBorrow_origin h hr
    obtain ⟨π₁, β₁_c, τ₁_p, τ₁_c, v₁_c, hr₁, hpos₁, htrace₁, hsubp, hsubc⟩ :=
      BindingRetargets.envRead_pinnedMutBorrow_targetC h hr₀
    have hπ : π₁ = π := EnvRead.pinnedMutBorrow_paths_eq_of_trace hr hr₁
      (hpos₁.trans hpos₀).symm (htrace₁.trans htrace₀)
    subst hπ
    obtain ⟨pos, P⟩ := π₁
    have he := EnvRead.det hr hr₁
    simp only [Value.pinnedMutBorrow.injEq] at he
    obtain ⟨-, rfl, -, -, rfl, rfl, rfl⟩ := he
    exact ⟨π₀, β₀_c, σ_p, σ_c, w_c, hr₀, hsubp, hsubc⟩
  · intro π ℓ α₀ β_c τ_p_0 τ_p τ_c v_c π_l vis α_l τ_f τs _ hl
    obtain ⟨π_l', vis', β, τs', hl', -⟩ :=
      BindingRetargets.envRead_mutLoan_target hD
        (fun p hp => (hwf.bindingsWf p hp).to_allowDead) h hl
    exact ⟨π_l', vis', β, τs', hl'⟩

private theorem BindingRetargets.envRead_sharedLoan_origin_or_fresh {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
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
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ true)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Ty}
    {β : Option Lifetime} {τ' : BC.Ty}
    (hread : EnvRead Ω' π
      (.shrBorrow ℓ α₀ τ₀ β τ')) :
    ∃ (π₀ : Path) (α : Option Lifetime) (τ : BC.Ty),
      EnvRead Ω π₀ (.shrBorrow ℓ α₀ τ₀ α τ) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe (Env.hctx Γ Ω) β α ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ τ' := by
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
          (Env.hiddenLive_of_lookup_hctx hsourceLook Γ)
      exact ⟨⟨π.pos, Q₀⟩, α, τ,
        EnvRead.base hsourceLook hsource, rfl,
        hbranches, hle, hsub⟩

private theorem RetargetedBindings.envRead_sharedLoan_target {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId}
    (h : RetargetedBindings D Δ Γ Ω Λ
      Ω.bindings Ω'.bindings)
    {π : Path} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value}
    (hread : EnvRead Ω π (.shrLoan vis ℓ α v_inner))
    (husable : UsableSharedLifetime (Env.hctx Γ Ω) α) :
    ∃ (π' : Path) (vis' : Bool) (β : Option Lifetime)
      (v'_inner : Value),
      EnvRead Ω' π' (.shrLoan vis' ℓ β v'_inner) ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftLe (Env.hctx Γ Ω) α β ∧
      SubtypeSteps D Δ (Env.hctx Γ Ω) v_inner v'_inner := by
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

/-! ### Transporting the cyclic loan/borrow pair

`Subtype-CyclicMutableLoan` preserves the loan identifier and the base future
type, `Subtype-CyclicMutableBorrow` preserves the loan identifier and the
retained value, so the payloads of `Env.WellFormed.{cmlToCmb,cmbToCml}` cross a
retargeting step unchanged (`Subtype.cyclicLinks`). -/

private theorem BindingRetargets.envRead_cyclicMutLoan_target {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π' : Path) (vis' : Bool) (β : Option Lifetime)
      (τs' : List BC.Ty),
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
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω' π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π₀ : Path) (vis₀ : Bool) (β : Option Lifetime)
      (τs₀ : List BC.Ty),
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
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (π' : Path) (β : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty),
      EnvRead Ω' π' (.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v_c) ∧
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
      obtain ⟨Q', β, τ'_p_0, τ'_p, τ'_c_0, τ'_c, htarget, htrace⟩ :=
        hrel.2.2.1.cyclicLinks.borrowTarget hinner
      exact ⟨⟨π.pos, Q'⟩, β, τ'_p_0, τ'_p, τ'_c_0, τ'_c,
        EnvRead.base htargetLook htarget, rfl, htrace,
        PathElems.branches_eq_of_borrowTrace_eq htrace⟩

private theorem BindingRetargets.envRead_cyclicMutBorrow_origin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω' π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (π₀ : Path) (β : Option Lifetime) (τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c : BC.Ty),
      EnvRead Ω π₀ (.cyclicMutBorrow ℓ Α_c β τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c v_c) ∧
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
      obtain ⟨Q₀, β, τ₀_p_0, τ₀_p, τ₀_c_0, τ₀_c, hsource, htrace⟩ :=
        hrel.2.2.1.cyclicLinks.borrowOrigin hinner
      exact ⟨⟨π.pos, Q₀⟩, β, τ₀_p_0, τ₀_p, τ₀_c_0, τ₀_c,
        EnvRead.base hsourceLook hsource, rfl, htrace,
        PathElems.branches_eq_of_borrowTrace_eq htrace⟩

private theorem PlaceEval.retargetEnv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hbindings : RetargetedBindings D Δ Γ Ω Λ
      Ω.bindings Ω'.bindings)
    {π π_out ρ : Path} {v out : Value}
    {P : Projs} {capa : Capa}
    (hpe : PlaceEval (Env.hctx Γ Ω) Ω π v P capa out π_out)
    (hroot : EnvRead Ω ρ v)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (pre' : Path) :
    ∃ out' π',
      PlaceEval (Env.hctx Γ Ω) Ω' pre' v P capa out' π' ∧
      SubtypeSteps D Δ (Env.hctx Γ Ω) out out' := by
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
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      obtain ⟨out', π', he, ht⟩ := ih
        (hroot.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π', .enterActivatedResBorrow rfl he, ht⟩
  | cyclicResBorrow hv hp hk hl hi ih =>
      have hr := BindingRetargets.reservedRecordsRel hbindings.forall₂
      obtain ⟨π_l, vis, β_l, ts, hl', hpos, htrace⟩ := hr.cyclicResLoan_target hl
      obtain ⟨out', π', he, ht⟩ := ih
        (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hcap (π_l ++ [PathElem.loan])
      exact ⟨out', π', .cyclicResBorrow hv hp hk hl' he, ht⟩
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
  | derefPinnedMutBorrow hv hP hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.deref])
      exact ⟨out', π',
        .derefPinnedMutBorrow rfl hP hallow hpe', hsteps⟩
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
        hwf.sbToSlH hroot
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
      have hall := hwf.allLive_read_hctx hroot
      have husable : UsableSharedLifetime (Env.hctx Γ Ω) β₀ :=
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
  | cyclicMutLoan hv hborrow hinner ih =>
      /- `PlaceProj-CyclicMutableLoan` jumps to the matching cyclic mutable
         borrow and continues in its retained value, discarding the incoming
         path exactly as `derefShrBorrow` does. Retargeting keeps both the
         loan identifier and the retained value, so the jump lands at the
         retargeted borrow and continues in the very same value. -/
      subst hv
      obtain ⟨π_b', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, hborrow', _, _, _⟩ :=
        BindingRetargets.envRead_cyclicMutBorrow_target
          hbindings.forall₂ hborrow
      have hroot' := hborrow.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (π_b' ++ [PathElem.cycle])
      exact ⟨out', π', .cyclicMutLoan rfl hborrow' hpe', hsteps⟩
  | enterVirtualBottom hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.bot])
      exact ⟨out', π',
        .enterVirtualBottom rfl hpe', hsteps⟩
  | enterDeadMutBorrow hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.bot])
      exact ⟨out', π',
        .enterDeadMutBorrow rfl hpe', hsteps⟩
  | enterDeadShrBorrow hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.bot])
      exact ⟨out', π',
        .enterDeadShrBorrow rfl hpe', hsteps⟩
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
  | fieldVariants hv hlookup hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fieldVariants rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.field _])
      exact ⟨out', π',
        .fieldVariants rfl hlookup hP hpe', hsteps⟩

private theorem PlaceEval.retarget_shared {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ₀ Λ : Finset LoanId}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hbindings : RetargetedBindings D Δ Γ Ω Λ₀
      Ω.bindings Ω'.bindings)
    {π π_out ρ : Path} {v v' out : Value}
    {P : Projs} {capa : Capa}
    (hpe : PlaceEval (Env.hctx Γ Ω) Ω π v P capa out π_out)
    (hroot : EnvRead Ω ρ v)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Λ v v')
    (pre' : Path) :
    ∃ out' π',
      PlaceEval (Env.hctx Γ Ω) Ω' pre' v' P capa out' π' ∧
      SubtypeSteps D Δ (Env.hctx Γ Ω) out out' := by
  obtain ⟨mid, π_mid, hmid, hsteps₀⟩ :=
    hpe.retargetEnv hwf hbindings hroot hcap pre'
  obtain ⟨out', π', hout, hsteps₁⟩ :=
    hsub.placeEval_sameEnv hmid hcap pre'
  exact ⟨out', π', hout,
    .trans hsteps₀ hsteps₁⟩

private theorem RetargetedBindings.sbToSl (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hbindings : RetargetedBindings D Δ Γ Ω Λ
      Ω.bindings Ω'.bindings) :
    ∀ {π_b' : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α' : Option Lifetime} {τ' : BC.Ty},
      EnvRead Ω' π_b'
        (.shrBorrow ℓ α₀ τ₀ α' τ') →
      ∃ (π_l' : Path) (vis' : Bool) (β' : Option Lifetime)
        (v_l' : Value),
        EnvRead Ω' π_l' (.shrLoan vis' ℓ β' v_l') ∧
        BC.LftLe (Env.hctx Γ Ω) (some α₀) β' ∧
        SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_l' τ₀ := by
  intro π_b' ℓ α₀ τ₀ α' τ' hborrow'
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  obtain ⟨π_b, α, τ, hborrow, hposBorrow,
      hbranchesBorrow, hα'α, hττ'⟩ :=
    BindingRetargets.envRead_sharedBorrow_origin hD (fun p hp => (hwf.bindingsWf p hp).to_allowDead)
      hpointwise hborrow'
  obtain ⟨π_l, visL, β, v_l, hloan, hα₀β, hshared⟩ :=
    hwf.sbToSlH hborrow
  have hallBorrow := hwf.allLive_read_hctx hborrow
  have husable : UsableSharedLifetime (Env.hctx Γ Ω) β :=
    ⟨α₀, hallBorrow.1, hα₀β⟩
  obtain ⟨π_l', visL', γ, v_l', hloan', hposLoan,
      hbranchesLoan, hβγ, hloanSteps⟩ :=
    hbindings.envRead_sharedLoan_target
      hloan husable
  have hrootLoan := hloan.append
    (Read.shrLoan rfl rfl (Read.base rfl rfl))
  have hwf_l := hwf.wellTyped_of_envRead_hctx hrootLoan
  /- Inherited blocker: unconditional shared-view preservation is admitted
  because Symbolic-Elim may erase the required view. -/
  have hshared' : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_l' τ₀ :=
    hloanSteps.sharedSubtype_of_hiddenLive hwf.declsWf hwf_l
      (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
        (.inr (hrootLoan.hidden_subset η hη))) hshared
  exact ⟨π_l', visL', γ, v_l', hloan', .trans hα₀β hβγ, hshared'⟩

private theorem BindingRetargets.mlToMbData (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_l' : Path} {vis' : Bool} {ℓ : LoanId} {α_l₀ α_l' : Lifetime}
    {τ_f : BC.Ty} {τs' : List BC.Ty}
    (hloan' : EnvRead Ω' π_l'
      (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs')) :
    ∃ (π_b' : Path) (α_b₀ : Lifetime)
      (α_b' : Option Lifetime) (τ_p_0' τ_p' : BC.Ty)
      (v_c' : Value),
      (EnvRead Ω' π_b' (.mutBorrow ℓ α_b₀ α_b' τ_p_0' τ_p' v_c') ∨
        ∃ τ_c', EnvRead Ω' π_b' (.pinnedMutBorrow ℓ α_b₀ α_b' τ_p_0' τ_p' τ_c' v_c')) ∧
      relatedMutb D Δ (Env.hctx Γ Ω) α_l₀ α_b₀
        τ_f τ_p' := by
  obtain ⟨π_l, vis, α_l, τs, hloan, hposLoan,
      hbranchesLoan, _, _⟩ :=
    BindingRetargets.envRead_mutLoan_origin hD (fun p hp => (hwf.bindingsWf p hp).to_allowDead) h hloan'
  obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_c,
      hborrow, hrelated⟩ :=
    hwf.mlToMbH hloan
  rcases hborrow with hborrow | ⟨τ_c, hborrow⟩
  · obtain ⟨π_b', α_b', τ_p', v_c',
        hborrow', hposBorrow, _, hbranchesBorrow, _,
        hpromise, _⟩ :=
      BindingRetargets.envRead_mutBorrow_target hD
        (fun p hp => (hwf.bindingsWf p hp).to_allowDead) h hborrow
    exact ⟨π_b', α_b₀, α_b', τ_p_0, τ_p', v_c', Or.inl hborrow',
      hrelated.1,
      BC.Subtype.trans
        hpromise hrelated.2⟩
  · obtain ⟨π_b', α_b', τ_p', τ_c', v_c', hborrow', hpromise⟩ :=
      BindingRetargets.envRead_pinnedMutBorrow_target h hborrow
    exact ⟨π_b', α_b₀, α_b', τ_p_0, τ_p', v_c', Or.inr ⟨τ_c', hborrow'⟩,
      hrelated.1, BC.Subtype.trans hpromise hrelated.2⟩

private theorem BindingRetargets.mbToMlData (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_b' : Path} {ℓ : LoanId} {α_b₀ : Lifetime}
    {α_b' : Option Lifetime} {τ_p_0' τ_p' : BC.Ty} {v_c' : Value}
    (hborrow' : EnvRead Ω' π_b'
      (.mutBorrow ℓ α_b₀ α_b' τ_p_0' τ_p' v_c')) :
    ∃ (π_l' : Path) (vis' : Bool) (α_l₀ α_l' : Lifetime)
      (τ_f : BC.Ty) (τs' : List BC.Ty),
      EnvRead Ω' π_l'
        (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs') ∧
      relatedMutb D Δ (Env.hctx Γ Ω) α_l₀ α_b₀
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
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings) :
    ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Ty}
      {τs τs' : List BC.Ty},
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
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings) :
    ∀ {π π' : Path} {ℓ : LoanId}
      {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Ty} {v v' : Value},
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
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω' π
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (π₀ : Path) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Ty) (w_c : Value),
      EnvRead Ω π₀ (.mutBorrow ℓ β₀ β τ_p_0 σ_p w_c) ∧
      π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      SubtypeSteps D Δ (Env.hctx Γ Ω) w_c v_c := by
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
  | .pinnedMutBorrow .. => 5
  | _ => 0

private theorem Value.loanKindIdx_eq_three {v : Value}
    (h : v.loanKindIdx = 3) :
    ∃ (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (w : Value),
      v = .shrLoan vis ℓ α w := by
  cases v with
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.loanKindIdx] at h
  | shrLoan vis ℓ α w => exact ⟨vis, ℓ, α, w, rfl⟩
  | lit | var | tuple | box | mutLoan | mutBorrow | deadMutBorrow
      | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan
      | shrBorrow | deadShrBorrow | adt | variants | bot | ifThenElse | fnPtr =>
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
    {Γ : BC.LftCtx} {Ω Ω' : Env}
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
  · obtain ⟨ρ, vis, β, ts, hr, hpos, htrace⟩ :=
      (BindingRetargets.reservedRecordsRel h).cyclicResLoan_origin hread
    exact Or.inl ⟨ρ, _, hr, rfl, rfl, hpos, PathElems.branches_eq_of_borrowTrace_eq htrace⟩

private theorem BindingRetargets.loanUnique (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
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
    {Γ : BC.LftCtx} {Ω Ω' : Env}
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
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    rotate_right
    · obtain ⟨π₀, β₀, β₀_c, σ_p, σ_c, w₀, hsource, hpos, htrace⟩ :=
        BindingRetargets.envRead_pinnedMutBorrow_origin h hread
      exact ⟨π₀, _, hsource, rfl, rfl, hpos, htrace⟩
    · obtain ⟨π₀, β₀, β, σ_p, w₀, hsource, hpos, htrace, _⟩ :=
        BindingRetargets.envRead_mutBorrow_origin h hread
      exact ⟨π₀, _, hsource, rfl, rfl, hpos, htrace⟩
    · obtain ⟨π₀, γ, σ_p_0, σ_p, σ_c_0, σ_c, hsource, hpos, htrace, _⟩ :=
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
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
    ⟨α'₀, α', τ'_p_0, τ'_p, w', rfl⟩ | ⟨Α_c', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, w', rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact EnvRead.mutBorrow_paths_eq_of_trace hread hread'
        htargetPos htargetTrace
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
    ⟨α'₀, α', τ'_p_0, τ'_p, w', rfl⟩ | ⟨Α_c', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, w', rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · simp [Value.borrowKindIdx] at hsame
    · exact EnvRead.cyclicMutBorrow_paths_eq_of_trace hread hread'
        htargetPos htargetTrace
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · simp [Value.borrowKindIdx] at hsame
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · simp [Value.borrowKindIdx] at hsame
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · exact EnvRead.pinnedMutBorrow_paths_eq_of_trace hread hread' htargetPos htargetTrace

private theorem BindingRetargets.cmlToCmbData {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_l' : Path} {vis' : Bool} {ℓ : LoanId} {α' : Option Lifetime}
    {τ_f : BC.Ty} {τs' : List BC.Ty}
    (hloan' : EnvRead Ω' π_l' (.cyclicMutLoan vis' ℓ Α_c α' τ_f τs')) :
    ∃ (π_b' : Path) (β' : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty)
      (v'_c : Value),
      EnvRead Ω' π_b' (.cyclicMutBorrow ℓ Α_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧
      HasType D Δ (Env.hctx Γ Ω) ∅ v'_c τ_f := by
  obtain ⟨π_l, vis, α, τs, hloan, _, _⟩ :=
    BindingRetargets.envRead_cyclicMutLoan_origin h hloan'
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := hwf.cmlToCmbH hloan
  obtain ⟨π_b', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, hborrow', _, _, _⟩ :=
    BindingRetargets.envRead_cyclicMutBorrow_target h hborrow
  exact ⟨π_b', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v_c, hborrow', htype⟩

private theorem BindingRetargets.cmbToCmlData {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_b' : Path} {ℓ : LoanId} {β' : Option Lifetime}
    {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty} {v'_c : Value}
    (hborrow' : EnvRead Ω' π_b' (.cyclicMutBorrow ℓ Α_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c)) :
    ∃ (π_l' : Path) (vis' : Bool) (α' : Option Lifetime)
      (τ_f : BC.Ty) (τs' : List BC.Ty),
      EnvRead Ω' π_l' (.cyclicMutLoan vis' ℓ Α_c α' τ_f τs') ∧
      HasType D Δ (Env.hctx Γ Ω) ∅ v'_c τ_f := by
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, hborrow, _, _, _⟩ :=
    BindingRetargets.envRead_cyclicMutBorrow_origin h hborrow'
  obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := hwf.cmbToCmlH hborrow
  obtain ⟨π_l', vis', α', τs', hloan', _, _⟩ :=
    BindingRetargets.envRead_cyclicMutLoan_target h hloan
  exact ⟨π_l', vis', α', τ_f, τs', hloan', htype⟩

/-- WF-CYCLE survives retargeting. The containment itself is *not* transported;
    it is rebuilt from the general path fact
    `EnvRead.cyclicMutBorrow_contains_of_branches_prefix`, whose only input is
    that the retargeted borrow's `branches` still sit below the retargeted
    loan's — and `branches` is exactly what both transports preserve. -/
private theorem RetargetedBindings.closedCycles {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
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
    {Γ : BC.LftCtx} {Ω Ω' : Env}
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
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings)
    {π : Path} {s : SymbolicId} {vis : Bool} {lv : Literal}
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
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resLoan | resBorrow | activatedResLoan | activatedResBorrow
  | cyclicResLoan | cyclicResBorrow | box | adt | variants | bot | ifThenElse | fnPtr =>
      cases ha

private theorem BindingRetargets.conditionalOrigin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings)
    {π : Path} {s : SymbolicId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Ty}
    (hr : EnvRead Ω' π (.ifThenElse s b v τ_i_0 τ)) :
    ∃ π₀ v₀ τ₀_i_0 τ₀, EnvRead Ω π₀ (.ifThenElse s b v₀ τ₀_i_0 τ₀) := by
  obtain ⟨π₀, w, hr₀, ha⟩ := BindingRetargets.namespaceOrigin h hr
    (a := .conditional s b) (by simp [Value.namespaceAtoms])
  cases w with
  | ifThenElse t b₀ v₀ τ₀_i_0 τ₀ =>
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨π₀, v₀, τ₀_i_0, τ₀, hr₀⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resLoan | resBorrow | activatedResLoan | activatedResBorrow
  | cyclicResLoan | cyclicResBorrow | box | adt | variants | bot | fnPtr =>
      cases ha

/-- Strict well-formedness along a context weakening that may kill lifetimes, for a value
    whose lifetimes are valid in the weaker context. `Value.WellFormed.mono` needs the
    weakening to kill nothing at the strict mode; here the lifetimes it kills are excluded
    by the value's validity in `Γ'`, and by `hUp` for the justifiers of hidden shared loans
    and cyclic covers: a justifier live in `Γ` below a lifetime live in `Γ'` stays live in
    `Γ'`. -/
theorem Value.WellFormed.mono_valid {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet}
    {v : Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hUp : ∀ (β : Option Lifetime) (α : Lifetime), BC.LftLe Γ β (some α) →
      BC.LftLive Γ' α → ¬ BC.LftDead Γ β → ¬ BC.LftDead Γ' β)
    (hIdx : ∀ γ ∈ Α, ¬ BC.LftDead Γ γ → ¬ BC.LftDead Γ' γ)
    (hval : v.AllValidLifetimes Γ')
    (hwf : v.WellFormed D Δ Γ Α false)
    (hrev : ∀ η ∈ v.hidden, η ∈ Γ.live → η ∈ Γ'.live) :
    v.WellFormed D Δ Γ' Α false := by
  have hperm : ∀ {v : Value} {Α : BC.LftSet}, v.WellFormed D Δ Γ Α true →
      (∀ η ∈ v.hidden, η ∈ Γ.live → η ∈ Γ'.live) → v.WellFormed D Δ Γ' Α true :=
    fun h hr => Value.WellFormed.mono hD hΓΓ' hFrozenSubset (fun h => absurd h (by simp)) h hr
  have hfilt : ∀ {w : Value} {μ : Option Lifetime} {Α : BC.LftSet} {allowDead : Bool},
      (∀ η ∈ w.hidden, η ∈ Γ.live → η ∈ Γ'.live) →
      w.WellFormed D Δ Γ' (BC.LftSet.filterLe Γ μ Α) allowDead →
      w.WellFormed D Δ Γ' (BC.LftSet.filterLe Γ' μ Α) allowDead := by
    intro w μ Α allowDead hr hw
    refine hw.change_alpha_of_hidden (BC.LftSet.filterLe_ctxLe_retarget hΓΓ')
      (fun η hη hm hn => ?_)
    obtain ⟨hl, -⟩ := BC.LftSet.mem_filterLe.mp hm
    exact absurd (hr η hη hl) hn
  have hfilter : ∀ {Α : BC.LftSet} {α₀ : Lifetime}, BC.LftLive Γ' α₀ →
      ∀ γ ∈ BC.LftSet.filterLe Γ (some α₀) Α, ¬ BC.LftDead Γ γ → ¬ BC.LftDead Γ' γ :=
    fun hα₀ γ hγ => hUp γ _ (BC.LftSet.mem_filterLe.mp hγ).2.1 hα₀
  have hinsert : ∀ {Α : BC.LftSet} {α : Option Lifetime}, BC.LftValid Γ' α →
      (∀ γ ∈ Α, ¬ BC.LftDead Γ γ → ¬ BC.LftDead Γ' γ) →
      ∀ γ ∈ insert α Α, ¬ BC.LftDead Γ γ → ¬ BC.LftDead Γ' γ := by
    intro Α α hα hΑ γ hγ hnd
    rcases Finset.mem_insert.mp hγ with h | h
    · subst h
      cases γ with
      | none => exact absurd (.emptyDead rfl) hnd
      | some a => exact fun hd => BC.LftDead.not_live hd (BC.LftValid_some.mp hα)
    · exact hΑ γ h hnd
  have hcover : ∀ {Α Α_c : BC.LftSet},
      (∀ γ ∈ Α, ¬ BC.LftDead Γ γ → ¬ BC.LftDead Γ' γ) →
      CyclicCover Γ Α Α_c false → CyclicCover Γ' Α Α_c false := by
    intro Α Α_c hΑ h g hg
    rcases h g hg with hdead | ⟨γ, hγ, hle, hnd⟩
    · exact absurd hdead.1 (by simp)
    · exact Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle, hΑ γ hγ hnd⟩
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet},
      (∀ γ ∈ Α, ¬ BC.LftDead Γ γ → ¬ BC.LftDead Γ' γ) →
      v.AllValidLifetimes Γ' →
      v.WellFormed D Δ Γ Α false →
      (∀ η ∈ v.hidden, η ∈ Γ.live → η ∈ Γ'.live) →
      sizeOf v < n → v.WellFormed D Δ Γ' Α false := by
    intro n
    induction n with
    | zero =>
        intro v Α hIdx hval hwf _ hsize
        omega
    | succ n ih =>
        intro v Α hIdx hval hwf hrv hsize
        have listKey : ∀ vs : List Value,
            Values.AllValidLifetimes Γ' vs →
            Values.WellFormed D Δ Γ Α vs false →
            (∀ η ∈ Values.hidden vs, η ∈ Γ.live → η ∈ Γ'.live) →
            sizeOf vs < n + 1 →
            Values.WellFormed D Δ Γ' Α vs false := by
          intro vs
          induction vs with
          | nil =>
              intro _ _ _ _
              trivial
          | cons v vs ihTail =>
              intro hval hwf hr hsize
              exact ⟨ih hIdx hval.1 hwf.1 (fun η hη => hr η (List.mem_append_left _ hη))
                  (by simp at hsize; omega),
                ihTail hval.2 hwf.2 (fun η hη => hr η (List.mem_append_right _ hη))
                  (by simp at hsize ⊢; omega)⟩
        cases v with
        | lit q lv => trivial
        | fnPtr f τs τ_fn =>
            exact (Value.WellFormed.fnPtr_mono hD hΓΓ' (fun h => absurd h (by simp))
              (Value.WellFormed.mono_allowDead hwf hD)).fnPtr_toStrict hD hval
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hIdx hval.1 hwf.1 (by simpa only [Value.hidden] using hrv) (by simp at hsize; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1.mono hΓΓ', hwf.2.2.2.2⟩
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ,
              hforget, hcopy⟩ := hwf
            exact ⟨τ, hlookup, hperm hwfInner (by simpa only [Value.hidden] using hrv),
              htype.mono hΓΓ', hvalueFrozen.mono hFrozenSubset, hwfτ,
              fun hconstraint => (hforget hconstraint).mono hΓΓ' (by simpa only [Value.hidden] using hrv), hcopy⟩
        | tuple vs =>
            exact listKey vs hval hwf (by simpa only [Value.hidden] using hrv) (by simp at hsize ⊢; omega)
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              fun hvis => hΓΓ'.lftDead (hwf.2.1 hvis),
              hwf.2.2.1.mono hΓΓ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ',
              hfilt (by simpa only [Value.hidden] using hrv)
                (ih (hfilter hval.1) hval.2.2.2.2 hwf.2.2.2.1 (by simpa only [Value.hidden] using hrv) (by simp_all; omega)),
              hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              hfilt (by simpa only [Value.hidden] using hrv)
                (ih (hfilter hval.1) hval.2.2.2.2.1 hc (by simpa only [Value.hidden] using hrv) (by simp at hsize; omega)),
              hcp, hpf, hs.mono hΓΓ',
              fun hv => ⟨hΓΓ'.lftDead (hh hv).1, (hh hv).2.1.mono hΓΓ',
                (hh hv).2.2.mono hΓΓ' (by simpa only [Value.hidden] using hrv)⟩, fun hv => hΓΓ'.lftDead (hvis hv), hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              fun hr => hΓΓ'.lftDead (hres hr),
              (hs.mono hΓΓ').retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hc, hpin.mono hΓΓ', hp, hf, hts⟩
        | activatedResLoan =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
              ih hIdx hval.2.2.1 hwf.2.2.1 (by simpa only [Value.hidden] using hrv) (by simp at hsize; omega), hwf.2.2.2.mono hΓΓ'⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hIdx hval.2.2.1 hwf.2.1 (by simpa only [Value.hidden] using hrv) (by simp at hsize; omega),
              hwf.2.2.mono hΓΓ'⟩
        | cyclicResLoan =>
            exact ⟨hΓΓ'.lftLe hwf.1, fun hv => hΓΓ'.lftDead (hwf.2.1 hv),
              hwf.2.2.1.mono hΓΓ', hperm hwf.2.2.2.1 (by simpa only [Value.hidden] using hrv),
              hwf.2.2.2.2.1.mono hΓΓ' (by simpa only [Value.hidden] using hrv), hwf.2.2.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              (hcover (hfilter hval.1) hwf.2.1).retarget
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.1, hwf.2.2.2.1.mono hΓΓ',
              (hwf.2.2.2.2.1.mono hΓΓ').retarget_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ o =>
            cases o with
            | none =>
                exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
                  hwf.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.2⟩
            | some w =>
                exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
                  hwf.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.2.1,
                  hwf.2.2.2.2.2.2.2.1.mono hΓΓ' (by simpa only [Value.hidden] using hrv),
                  hwf.2.2.2.2.2.2.2.2.1,
                  ih hIdx hval.2.2.2.2.2 hwf.2.2.2.2.2.2.2.2.2
                    (by simpa only [Value.hidden] using hrv) (by simp_all; omega)⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨fun hvis => hΓΓ'.lftDead (hwf.1 hvis),
              hcover hIdx hwf.2.1,
              hwf.2.2.1.mono hΓΓ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ v =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1,
              hwf.2.2.1.mono hΓΓ', hperm hwf.2.2.2.1 (by simpa only [Value.hidden] using hrv),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1.mono hΓΓ',
              hwf.2.2.2.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.2.2.2⟩
        | pinnedMutBorrow _ _ _ _ _ _ v =>
            exact ⟨hwf.1.mono hΓΓ', hwf.2.1, hwf.2.2.1.mono hΓΓ',
              hfilt (by simpa only [Value.hidden] using hrv) (hperm hwf.2.2.2.1 (by simpa only [Value.hidden] using hrv)),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hΓΓ'.lftDead hwf.2.2.2.2.2.2⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨ih hIdx hval.2.2.1 hwf.1 (by simpa only [Value.hidden] using hrv) (by simp_all; omega),
              hΓΓ'.lftLe hwf.2.1,
              hwf.2.2.1.mono (hΓΓ'.kill _),
              hwf.2.2.2.1.mono hΓΓ',
              hwf.2.2.2.2.1.mono hΓΓ' (by simpa only [Value.hidden] using hrv),
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α v =>
            change v.WellFormed D Δ Γ Α false at hwf
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.fakeMutLoan α v) := by
              simp only [Value.fakeMutLoan.sizeOf_spec]
              omega
            exact ih (v := v) hIdx hval.2 hwf (by simpa only [Value.hidden] using hrv) (by omega)
        | shrLoan vis ℓ α v =>
            refine ⟨fun hvis => ?_, ih ?_ hval.2 hwf.2 (by simpa only [Value.hidden] using hrv) (by simp at hsize; omega)⟩
            · rcases hwf.1 hvis with hdead | ⟨γ, hγ, hle, hnd⟩
              · exact absurd hdead.1 (by simp)
              · exact Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle, hIdx γ hγ hnd⟩
            · cases vis with
              | true => exact hinsert hval.1 hIdx
              | false => exact hIdx
        | shrBorrow _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1.mono hΓΓ',
              hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow _ _ _ o =>
            cases o with
            | none => exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ', hwf.2.2.2⟩
            | some w =>
                exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ', hwf.2.2.2.1,
                  hwf.2.2.2.2.1.mono hΓΓ' (by simpa only [Value.hidden] using hrv),
                  hwf.2.2.2.2.2.1,
                  ih hIdx hval.2.2.2 hwf.2.2.2.2.2.2
                    (by simpa only [Value.hidden] using hrv) (by simp_all; omega)⟩
        | box v =>
            change v.WellFormed D Δ Γ Α false at hwf
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            exact ih (v := v) hIdx hval hwf (by simpa only [Value.hidden] using hrv) (by omega)
        | bot vopt _ =>
            cases vopt with
            | none => exact hwf
            | some v =>
                exact ⟨hwf.1.mono hΓΓ' (by simpa only [Value.hidden] using hrv), hwf.2.1,
                  ih hIdx hval hwf.2.2.1 (by simpa only [Value.hidden] using hrv) (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs ηs ζ φ =>
            have hvals : Values.AllValidLifetimes Γ' vs := by
              cases αs with
              | none => exact hval.2
              | some αs => exact hval.2.2.2.2
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨T_d, hd, hshape, hα, hτ, hn, hc, hnc, hlen, hcompat, htype, hvs, hwfa⟩ := hwf
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            exact ⟨T_d, hd, hshape,
              (fun αs θ₀ he => let h := hα αs θ₀ he; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono hΓΓ'⟩),
              hτ, hn, hc, hnc, hlen, hcompat,
              fun hc' k hk hk' => (htype hc' k hk hk').mono (hΓΓ'.kill _),
              listKey vs hvals hvs
                (fun η hη => hrv η (by simp only [Value.hidden]; exact List.mem_append_right _ hη))
                hvsSize, hwfa⟩
        | variants T m τs vs V =>
            exact ⟨hwf.1, hwf.2.1,
              listKey vs hval.1 hwf.2.2 (by simpa only [Value.hidden] using hrv)
                (by simp at hsize ⊢; omega)⟩
  exact key (sizeOf v + 1) hIdx hval hwf hrev (Nat.lt_succ_self _)


theorem RetargetedBindings.wellFormedAndLive (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hval : Env.AllValidLifetimes Γ Ω')
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.WellFormedAndLive D Δ Γ Ω' := by
  have hctx : Env.hctx Γ Ω' = Env.hctx Γ Ω := hbindings.hctx_eq hU
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  have hr := BindingRetargets.reservedRecordsRel hpointwise
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := by
      rw [hctx]
      exact BindingRetargets.bindingsWf hpointwise
    mlToMbH := by
      rw [hctx]
      exact BindingRetargets.mlToMbData hD hwf hpointwise
    mbToMlH := by
      rw [hctx]
      exact BindingRetargets.mbToMlData hD hwf hpointwise
    cmlToCmbH := by
      rw [hctx]
      exact BindingRetargets.cmlToCmbData hwf hpointwise
    cmbToCmlH := by
      rw [hctx]
      exact BindingRetargets.cmbToCmlData hwf hpointwise
    rlToRbH := by
      rw [hctx]
      intro π_l res vis ℓ a₀ b₀ β α p f ts c hl
      obtain ⟨ρ_l, res₀, vis₀, α₀, p₀, c₀, β₀, ts₀, hl₀, hp₀, hpos, htrace⟩ := hr.resLoan_origin hl
      obtain ⟨ρ_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRbH hl₀
      obtain ⟨π_b, res_b', α_b', ts_b', β_b', g_b', f_b', hb', hf', hpos', htrace'⟩ :=
        hr.resBorrow_target hb
      exact ⟨π_b, res_b', α_b', β_b', p_b, g_b', f_b', ts_b', hb', BC.SubtypeM.trans hp₀ hp,
        BC.SubtypeM.trans hf' hf⟩
    rbToRlH := by
      rw [hctx]
      intro π_b res_b ℓ a₀ α b₀ β p g f ts hb
      obtain ⟨ρ_b, res₀, α₀, ts₀, β₀, g₀, f₀, hb₀, hf₀, hpos, htrace⟩ := hr.resBorrow_origin hb
      obtain ⟨ρ_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRlH hb₀
      obtain ⟨π_l, res', vis', α_l', p_l', c', β_l', ts_l', hl', hp', hpos', htrace'⟩ := hr.resLoan_target hl
      exact ⟨π_l, res', vis', α_l', β_l', p_l', f_l, ts_l', c', hl', BC.SubtypeM.trans hp' hp, BC.SubtypeM.trans hf₀ hf⟩
    crlToCrbH := by
      rw [hctx]
      intro π_l vis ℓ Α_c b₀ β f ts c hl
      obtain ⟨ρ_l, vis₀, β₀, ts₀, hl₀, hpos, htrace⟩ := hr.cyclicResLoan_origin hl
      obtain ⟨ρ_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrbH hl₀
      obtain ⟨π_b, β_b', ts_b', g_b', f_b', hb', hf', hpos', htrace'⟩ :=
        hr.cyclicResBorrow_target hb
      exact ⟨π_b, β_b', g_b', f_b', p, ts_b', hb', ht, BC.SubtypeM.trans hf' hf⟩
    crbToCrlH := by
      rw [hctx]
      intro π_b ℓ Α_c b₀ β g f p ts hb
      obtain ⟨ρ_b, β₀, ts₀, g₀, f₀, hb₀, hf₀, hpos, htrace⟩ := hr.cyclicResBorrow_origin hb
      obtain ⟨ρ_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrlH hb₀
      obtain ⟨π_l, vis', β_l', ts_l', hl', hpos', htrace'⟩ := hr.cyclicResLoan_target hl
      exact ⟨π_l, vis', β_l', f_l, ts_l', c, hl', ht, BC.SubtypeM.trans hf₀ hf⟩
    loanUnique := BindingRetargets.loanUnique hD hwf
      (hbindings.envSharedLoanUnique hwf) hpointwise
    borrowUnique := BindingRetargets.borrowUnique hwf hpointwise
    sbToSlH := by
      rw [hctx]
      exact hbindings.sbToSl hD hwf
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
    allLive := hval
  }

/-- `RetargetedBindings.wellFormedAndLive` for a retargeting that keeps the hidden lifetimes. -/
theorem RetargetedBindings.wellFormedAndLive_of_hidden_eq (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.WellFormedAndLive D Δ Γ Ω' := by
  have hval : Env.AllValidLifetimes Γ Ω' := by
    unfold Env.AllValidLifetimes
    intro p hp
    rw [Value.AllValidLifetimes.hctx_iff, hbindings.hidden_eq]
    exact Value.AllValidLifetimes.hctx_iff.mp
      (BindingRetargets.allValidLifetimes hbindings.forall₂ p hp)
  exact hbindings.wellFormedAndLive hD hwf hval hU

/-! ### `frozen_kill_steps` across a retargeting: the kept borrows -/

theorem Env.insideFoldedHiding_iff_along {Ω : Env} {π : Path} {α₀ : Lifetime} :
    Ω.InsideFoldedHiding π α₀ ↔
      ∃ b v, Ω.bindings[π.pos]? = some (b, v) ∧ v.InsideFoldedHidingAlong π.projs α₀ := by
  obtain ⟨p, P⟩ := π
  constructor
  · rintro ⟨⟨q, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hP, hr, hη⟩
    change q = p at hpos
    subst hpos
    cases hr with
    | base hl hrd =>
        obtain ⟨⟨b, v⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
        simp only at hv
        subst hv
        exact ⟨b, _, hget, Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrd, hη⟩
  · rintro ⟨b, v, hv, Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
    exact ⟨⟨p, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hP,
      .base (by simp [Env.lookup, hv]) hr, hη⟩

/-- A borrow of the target of a retargeting kept, in the same binding, from a source borrow whose
    `frozen_kill_steps` obligations are those of the target: a folded ancestor hiding `α₀` of
    the source position is one of the target position, and the live-form clause at the target
    position is one at the source position, unless the borrow is dead. -/
def Env.KeptFrom (Ω Ω' : Env) (π' : Path) (s : MutBorrowSig) : Prop :=
  ∃ b v v', Ω.bindings[π'.pos]? = some (b, v) ∧ Ω'.bindings[π'.pos]? = some (b, v') ∧
    ∃ P w, Read v P (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w) ∧
      (b = .anon ∨ ¬ v.VisibleAlong P) ∧ w.toBC = s.τ_c ∧
      (∀ a, v.InsideFoldedHidingAlong P a → v'.InsideFoldedHidingAlong π'.projs a) ∧
      (Ω'.InsideFoldedNotHiding π' s.α₀ → s.α = none ∨ v.InsideFoldedNotHidingAlong P s.α₀)

/-- The borrows of the target of a retargeting in the scope of `frozen_kill_steps` that
    `Env.KeptFrom`, `Env.ForgetCovered` and `Env.AnonForgetCovered` do not cover: a borrow at a
    position BC sees inside a content carrying a hiding evidence (`Value.EvidenceBorrowAt`) other than a forgettable one covering it (an
    activated reserved borrow or loan, a folded field, or a live borrow of a forgettable content
    whose target position asks for the live form), and a live borrow kept from inside a content
    the subtyping reveals whose target position asks for the live form. -/
def Env.RetargetResidual (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env)
    (π' : Path) (s : MutBorrowSig) : Prop :=
  ∃ b v', Ω'.bindings[π'.pos]? = some (b, v') ∧
    (((∃ nh, v'.EvidenceBorrowAt D Δ (Env.hctx Γ Ω) π'.projs s nh) ∧
        ¬ v'.ForgetEvidenceAt D Δ (Env.hctx Γ Ω) π'.projs s) ∨
      (∃ v, Ω.bindings[π'.pos]? = some (b, v) ∧ v.KeptBorrowAt v' π'.projs s false ∧
        s.α ≠ none ∧ v'.InsideFoldedNotHidingAlong π'.projs s.α₀))

/-- **Kill-steps of the kept borrows.** A borrow of the target kept from a source borrow has the
    kill-steps `frozen_kill_steps` asks of it: the source borrow is in the scope of the source's
    `frozen_kill_steps` with the same exemption and live-form obligations, and the kill-step
    typing only reads the signature. -/
theorem Env.FrozenKillStepsV1.of_keptFrom {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hfks : Env.FrozenKillStepsV1 D Δ Γ Ω) (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hA : Ω'.anchors = Ω.anchors)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω'))
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value}
    (hprem : α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
      (Ω'.OutsideCurFrame π' ∧ α₀ ∉ Γ.frozen ∪ Ω'.hidden.toFinset))
    (hex : ¬ Ω'.InsideFoldedHidingChain π' α₀)
    (hk : Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩) :
    (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
        HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
      (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p) := by
  obtain ⟨b, v, v', hsrc, htgt, P, w, hrP, hnP, hwP, hH, hNH⟩ := hk
  change w.toBC = w'.toBC at hwP
  have hread : EnvRead Ω ⟨π'.pos, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base (by simp [Env.lookup, hsrc]) hrP
  have hnvis : ¬ Ω.VisiblePath ⟨π'.pos, P⟩ := by
    rintro ⟨x, u, hu, hvu⟩
    change Ω.bindings[π'.pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    rcases hnP with hn | hn
    · cases hn
    · exact hn hvu
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl fun p => by rw [hA]
  have hout : Ω'.OutsideCurFrame π' → Ω.OutsideCurFrame ⟨π'.pos, P⟩ := fun h => by
    unfold Env.OutsideCurFrame at h ⊢
    rw [← hcur]
    exact h
  have hprem₀ : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame ⟨π'.pos, P⟩ ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset) := by
    by_cases hh : α₀ ∈ Ω.hidden
    · refine .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh, fun hp => ?_⟩)
      rw [← hP] at hp
      rcases hprem with h | ⟨-, hf⟩
      · exact (Finset.mem_sdiff.mp h).2 hp
      · exact hf (Finset.mem_union_right _ (Env.prot_subset_hidden Γ Ω' hp))
    · rcases hprem with h | ⟨h, hf⟩
      · exact absurd (hhid _ (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1)) hh
      · refine .inr ⟨hout h, fun hm => ?_⟩
        rcases Finset.mem_union.mp hm with hm | hm
        · exact hf (Finset.mem_union_left _ hm)
        · exact hh (List.mem_toFinset.mp hm)
  have hT : ∀ β, Ω.InsideFoldedHiding ⟨π'.pos, P⟩ β → Ω'.InsideFoldedHiding π' β := by
    intro β hi
    obtain ⟨b₀, u, hu, hiu⟩ := Env.insideFoldedHiding_iff_along.mp hi
    change Ω.bindings[π'.pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    exact Env.insideFoldedHiding_iff_along.mpr ⟨b, v', htgt, hH β hiu⟩
  have hex₀ : ¬ Ω.InsideFoldedHidingChain ⟨π'.pos, P⟩ α₀ := by
    refine fun hi => hex ?_
    rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hη, hi⟩
    · exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inl (hT α₀ hi))
    · have hi' := hT η hi
      have hηh : η ∈ Ω'.hidden := by
        obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, -, -, hr, hm⟩ := hi'
        exact EnvRead.hidden_subset hr η (by simp [Value.hidden, hm])
      exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inr ⟨η,
        Env.chain_of_hidden (fun p hp => by rw [hA]; exact hp)
          (fun y z h _ => Env.mem_hidden_of_mem_anchors (by rw [hA]; exact h)) hη hηh, hi'⟩)
  obtain ⟨hlive, hkill⟩ := hfks ⟨π'.pos, P⟩ ℓ α₀ α τ_p_0 τ_p w
    ⟨hread, hnvis, hprem₀, hex₀⟩
  have hty : ∀ {Ξ : BC.LftCtx}, HasType D Δ Ξ ∅ w τ_p → HasType D Δ Ξ ∅ w' τ_p := by
    intro Ξ h
    unfold HasType at h ⊢
    rwa [hwP] at h
  refine ⟨fun hc => HasType.mono hle (hty (hlive ?_)),
    fun hα => HasType.mono (BC.Ctx.Le.kill hle _) (hty (hkill hα))⟩
  rcases hc with hc | hc
  · exact .inl hc
  · obtain ⟨x, u, hu, -⟩ := Env.insideFoldedNotHiding_iff_along.mp hc
    rw [htgt] at hu
    cases hu
    rcases hNH hc with hn | hn
    · exact .inl hn
    · exact .inr (Env.insideFoldedNotHiding_iff_along.mpr ⟨x, v, hsrc, hn⟩)

/-- A borrow of the target of a retargeting at a position BC sees inside a forgettable content
    (`Value.ForgetEvidenceAt`), in a well-formed binding. -/
def Env.ForgetCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env)
    (π' : Path) (s : MutBorrowSig) : Prop :=
  ∃ b v', Ω'.bindings[π'.pos]? = some (b, v') ∧ v'.WellFormed D Δ (Env.hctx Γ Ω) ∅ ∧
    v'.ForgetEvidenceAt D Δ (Env.hctx Γ Ω) π'.projs s

/-- **Kill-steps of the borrows of a forgettable content** (the `forgettable` kind of
    `HidingEvidence`, `reports/bc3-gframe.md` §1.3): Forgettable-MutableBorrow gives the killed
    form at the current lifetime, hence at `α₀` (local well-formedness: `α ≤ α₀`), and the
    live form when the borrow is dead. -/
theorem Env.ForgetCovered.killSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hD : D.WellFormed)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω'))
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hr : EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hk : Env.ForgetCovered D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩) :
    (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
        HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
      (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p) := by
  obtain ⟨b, v', htgt, hwf', c, R, w, Α, inside, hf, hcl, hv, hrc, hw, hcase⟩ := hk
  change w.toBC = w'.toBC at hw
  have hrd : Read v' π'.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        simp only [Env.lookup, htgt, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact hrd
  have hsub : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt α) ∅ w'.toBC τ_p :=
    hw ▸ Forgettable.visibleAlong_mutBorrow hf hcl hv hrc
  obtain ⟨Α', hwm⟩ := hwf'.read hrd hD
  have hdead : α = none → HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p := by
    intro hα
    subst hα
    exact HasType.mono hle hsub
  refine ⟨fun hc => ?_, fun _ => HasType.mono (BC.Ctx.Le.kill hle _)
    (hsub.mono (BC.Ctx.Le.kill_le hwm.1))⟩
  rcases hc with hc | hc
  · exact hdead hc
  · rcases hcase with hα | hn
    · exact hdead hα
    · obtain ⟨x, u, hu, hnu⟩ := Env.insideFoldedNotHiding_iff_along.mp hc
      rw [htgt] at hu
      cases hu
      exact absurd hnu hn

/-- A borrow of an anonymous binding of the target at a position its value shows BC: anonymous
    bindings stay forgettable across a retargeting (`BindingRetargets`), so
    Forgettable-MutableBorrow types its content. -/
def Env.AnonForgetCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env)
    (π' : Path) : Prop :=
  ∃ v', Ω'.bindings[π'.pos]? = some (.anon, v') ∧
    v'.WellFormed D Δ (Env.hctx Γ Ω) ∅ ∧
    Forgettable D Δ (Env.hctx Γ Ω) ∅ false v' ∧ v'.UnfoldedClean ∧
    v'.VisibleAlong π'.projs

theorem Env.AnonForgetCovered.killSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hD : D.WellFormed)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω'))
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hr : EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hk : Env.AnonForgetCovered D Δ Γ Ω Ω' π') :
    (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
        HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
      (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p) := by
  obtain ⟨v', htgt, hwf', hf, hcl, hv⟩ := hk
  have hrd : Read v' π'.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        simp only [Env.lookup, htgt, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact hrd
  have hsub : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt α) ∅ w'.toBC τ_p :=
    Forgettable.visibleAlong_mutBorrow hf hcl hv hrd
  obtain ⟨Α', hwm⟩ := hwf'.read hrd hD
  refine ⟨fun hc => ?_, fun _ => HasType.mono (BC.Ctx.Le.kill hle _)
    (hsub.mono (BC.Ctx.Le.kill_le hwm.1))⟩
  rcases hc with hα | hc
  · subst hα
    exact HasType.mono hle hsub
  · obtain ⟨x, u, hu, -⟩ := Env.insideFoldedNotHiding_iff_along.mp hc
    rw [htgt] at hu
    cases hu

/-- **Every target borrow in the scope of `frozen_kill_steps` is kept or residual.** -/
theorem RetargetedBindings.keptFrom_or_residual {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hD : D.WellFormed)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hcl : ∀ p ∈ Ω.bindings, p.2.UnfoldedClean)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hr : EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hvis : ¬ Ω'.VisiblePath π') :
    Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ ∨
      Env.ForgetCovered D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ ∨
      Env.AnonForgetCovered D Δ Γ Ω Ω' π' ∨
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ := by
  cases hr with
  | base hl hrd =>
      obtain ⟨⟨b, v'⟩, htgt, hv⟩ := Option.map_eq_some_iff.mp hl
      simp only at hv
      subst hv
      obtain ⟨⟨b₀, v⟩, hsrc, hb, hanon, hsub, -, hwf', -⟩ :=
        BindingRetargets.getElem?_target hbindings.forall₂ htgt
      simp only at hb
      subst hb
      have hinvis : b₀ = .anon ∨ ¬ v'.VisibleAlong π'.projs := by
        cases b₀ with
        | anon => exact .inl rfl
        | named x => exact .inr fun hvv => hvis ⟨x, v', htgt, hvv⟩
      by_cases heq : v = v'
      · subst heq
        refine .inl ⟨b₀, v, v, hsrc, htgt, π'.projs, w', hrd, hinvis, rfl, fun _ h => h,
          fun hn => ?_⟩
        obtain ⟨x, u, hu, hnu⟩ := Env.insideFoldedNotHiding_iff_along.mp hn
        rw [htgt] at hu
        cases hu
        exact .inr hnu
      by_cases hvv : v'.VisibleAlong π'.projs
      · rcases hinvis with hb | hb
        · subst hb
          exact .inr (.inr (.inl ⟨v', htgt, hwf',
            hanon rfl (hdrop (List.mem_of_getElem? hsrc) rfl),
            UnfoldedClean.of_wellFormed hD hwf', hvv⟩))
        · exact absurd hvv hb
      · obtain ⟨nh, hk | he⟩ := hsub.invisibleKeptAt
          (hcl _ (List.mem_of_getElem? hsrc)) π'.projs ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ w' hrd rfl hvv
        · by_cases hcov : nh = true ∨ α = none ∨
              ¬ v'.InsideFoldedNotHidingAlong π'.projs α₀
          · obtain ⟨P, w, hrP, hnP, hwP, hH, hNH⟩ := hk
            refine .inl ⟨b₀, v, v', hsrc, htgt, P, w, hrP, .inr hnP, hwP, hH, fun hn₀ => ?_⟩
            obtain ⟨x, u, hu, hn⟩ := Env.insideFoldedNotHiding_iff_along.mp hn₀
            rw [htgt] at hu
            cases hu
            rcases hcov with hc | hc | hc
            · exact .inr (hNH hc hn)
            · exact .inl hc
            · exact absurd hn hc
          · simp only [not_or, Bool.not_eq_true, not_not] at hcov
            obtain ⟨rfl, hα, hnh⟩ := hcov
            exact .inr (.inr (.inr ⟨b₀, v', htgt, .inr ⟨v, hsrc, hk, hα, hnh⟩⟩))
        · by_cases hfe : v'.ForgetEvidenceAt D Δ (Env.hctx Γ Ω) π'.projs
              ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩
          · exact .inr (.inl ⟨b₀, v', htgt, hwf', hfe⟩)
          · exact .inr (.inr (.inr ⟨b₀, v', htgt, .inl ⟨⟨nh, he⟩, hfe⟩⟩))

/-- **`frozen_kill_steps` across a retargeting**, from the source's, given the kill-steps of the
    residual borrows (`Env.RetargetResidual`). -/
theorem RetargetedBindings.frozenKillSteps_of_residual {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hD : D.WellFormed)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hcl : ∀ p ∈ Ω.bindings, p.2.UnfoldedClean)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hfks : Env.FrozenKillStepsV1 D Δ Γ Ω) (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hres : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      (α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
        (Ω'.OutsideCurFrame π' ∧ α₀ ∉ Γ.frozen ∪ Ω'.hidden.toFinset)) →
      (¬ Ω'.InsideFoldedHidingChain π' α₀) →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
          HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p))
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.FrozenKillStepsV1 D Δ Γ Ω' := by
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [hbindings.hctx_eq hU]
    exact BC.Ctx.Le.refl _
  rintro π' ℓ α₀ α τ_p_0 τ_p w' ⟨hr, hvis, hprem, hex⟩
  rcases hbindings.keptFrom_or_residual hD hcl hdrop hr hvis with hk | hk | hk | hk
  · exact hfks.of_keptFrom hhid hbindings.anchors_eq hle hcur hprem hex hk
  · exact hk.killSteps hD hle hr
  · exact hk.killSteps hD hle hr
  · exact hres π' ℓ α₀ α τ_p_0 τ_p w' hr hvis hprem hex hk

/-! ### `hidden_pinned` across a retargeting: the exposed borrows -/

/-- No borrow BC sees in the source has the loan `ℓ` and the initial lifetime `α₀`: a dead
    mutable borrow of the target with them is exposed by the retargeting (G1,
    `reports/bc3-hp-gaps.md`). -/
def Env.ExposedBorrow (Ω : Env) (ℓ : LoanId) (α₀ : Lifetime) : Prop :=
  ¬ ∃ (π : Path) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Ω.VisiblePath π

/-- An exposed borrow was at a position BC does not see in the same binding of the source
    (`Subtype.mutBorrowInitOrigin`: subtyping creates no mutable borrow). -/
theorem RetargetedBindings.exposed_invisible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    {π' : Path} {b : BC.Binder} {v' : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (htgt : Ω'.bindings[π'.pos]? = some (b, v'))
    (hrd : Read v' π'.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hex : Env.ExposedBorrow Ω ℓ α₀) :
    ∃ (root : Value) (P : PathElems) (α₁ : Option Lifetime) (τ_p₁ : BC.Ty) (w : Value),
      Ω.bindings[π'.pos]? = some (b, root) ∧ Read root P (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p₁ w) ∧
      ¬ Ω.VisiblePath ⟨π'.pos, P⟩ := by
  obtain ⟨⟨b₀, root⟩, hsrc, hb, -, hsub, -⟩ :=
    BindingRetargets.getElem?_target hbindings.forall₂ htgt
  simp only at hb
  subst hb
  obtain ⟨P, α₁, τ₁, w, hrP⟩ := hsub.mutBorrowInitOrigin π'.projs ℓ α₀ α τ_p_0 τ_p w' hrd
  have hread : EnvRead Ω ⟨π'.pos, P⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w) :=
    .base (by simp [Env.lookup, hsrc]) hrP
  exact ⟨root, P, α₁, τ₁, w, hsrc, hrP, fun hv => hex ⟨_, α₁, τ_p_0, τ₁, w, hread, hv⟩⟩

/-- **The exposed borrows after policy P's pins**: a dead mutable borrow of the target exposed
    by the retargeting of a source whose pins are done (`Env.HiddenDeadPinned`) was live in the
    source, or at a position the pins do not reach (below a virtual mutable loan, an activated
    reserved borrow or loan, an inactive reserved loan, a bottom, …): the G1 cases that need a
    lowering of the current lifetime first, and the reveals. A live one is not at a position
    `low` admits (the borrows policy P lowers then pins, `Env.LowerableLiveAt`). -/
def Env.ExposedUnpinned (Γ : BC.LftCtx) (pins : Value → PathElems → Prop) (low : Path → Prop)
    (Ω : Env) (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) : Prop :=
  ∃ (x : String) (root : Value) (P : PathElems) (α₁ : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Ω.bindings[π'.pos]? = some (.named x, root) ∧
    Read root P (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath ⟨π'.pos, P⟩ ∧
    ((α₁ ≠ none ∧ ¬ low ⟨π'.pos, P⟩) ∨ ¬ pins root P ∨ α₀ ∈ Env.prot Γ Ω)

theorem RetargetedBindings.exposedUnpinned {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    {pins : Value → PathElems → Prop} (hpin : Ω.HiddenDeadPinned Γ pins)
    {low : Path → Prop} (hlow : ∀ ρ, ¬ low ρ)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hr : EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w')) (hvis : Ω'.VisiblePath π')
    (hex : Env.ExposedBorrow Ω ℓ α₀) (hα₀ : α₀ ∈ Ω'.hidden) :
    Env.ExposedUnpinned Γ pins low Ω π' ℓ α₀ := by
  obtain ⟨x, v', htgt, -⟩ := hvis
  have hrd : Read v' π'.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        simp only [Env.lookup, htgt, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact hrd
  obtain ⟨root, P, α₁, τ₁, w, hsrc, hrP, hnv⟩ := hbindings.exposed_invisible htgt hrd hex
  refine ⟨x, root, P, α₁, τ_p_0, τ₁, w, hsrc, hrP, hnv, ?_⟩
  by_cases hα₁ : α₁ = none
  · subst hα₁
    by_cases hP : α₀ ∈ Env.prot Γ Ω
    · exact .inr (.inr hP)
    exact .inr (.inl fun hpa => hpin ⟨π'.pos, P⟩ x root ℓ α₀ τ_p_0 τ₁ w hsrc hrP hpa hP (hhid _ hα₀))
  · exact .inl ⟨hα₁, hlow _⟩

/-- **`hidden_pinned` of a well-formed target from the source's, up to the exposed borrows.**
    Every initial lifetime BC sees other than that of a dead mutable borrow shows in a BC view
    (`Env.HiddenPinnedPending.of_wf`); a dead mutable borrow BC sees in the target whose loan and
    initial lifetime a borrow BC sees in the source carries has a non-hidden initial lifetime by
    the source's `hidden_pinned`. -/
theorem Env.HiddenPinned.of_exposed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hp : Ω.HiddenPinned Γ) (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hP : Env.prot Γ Ω ⊆ Env.prot Γ Ω')
    (hwf' : Env.WellFormedAndLive D Δ Γ Ω') (hhw' : Env.HiddenWf Γ Ω')
    (hup' : Env.UpWf Γ Ω') (houter' : Env.OuterPinned Γ Ω')
    (hexp : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') → Ω'.VisiblePath π' →
      ¬ Ω'.OutsideCurFrame π' → Env.ExposedBorrow Ω ℓ α₀ → α₀ ∈ Ω'.hidden →
        α₀ ∈ Env.prot Γ Ω') :
    Ω'.HiddenPinned Γ := by
  refine (Env.HiddenPinnedPending.of_wf hwf' hhw' hup' houter').hiddenPinnedW ?_
  intro π' ℓ α₀ τ_p_0 τ_p w' hr hvis hcur hα₀
  by_cases hex : Env.ExposedBorrow Ω ℓ α₀
  · exact hexp π' ℓ α₀ τ_p_0 τ_p w' hr hvis hcur hex hα₀
  · obtain ⟨π, α, τ_p_0', τ_p', w, hr₀, hv₀⟩ := not_not.mp hex
    exact hP (hp.prot_of_visible hr₀ hv₀ (hhid _ hα₀))

/-- **The pinnable origin of the mutable borrows of a retargeting** (design v16 §3.3, §5.2,
    K1): an unpinned mutable borrow of the target, at a position pinnable for its hidden
    initial lifetime `α₀`, is one of the source at a position pinnable for `α₀`. By
    `Subtype.pinOriginW`: subtyping keeps every blocker with its content, keeps the virtual
    mutable loans live (Subtype-VirtualMutableLoan-Dead-Left never applies to a source that is
    `all_valid`), and keeps every reserved loan on the path. The reservation flag (Subtype-ReservedLoan `¬res → res'`) is the hypothesis `hkeep₀`. -/
theorem RetargetedBindings.pinOrigin_of_keep {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hkeep₀ : ∀ (pos : Nat) (b : Binder) (v root' : Value), Ω.bindings[pos]? = some (b, v) →
      Ω'.bindings[pos]? = some (b, root') → ∀ (r : LoanId) (Q₁ Q₁' : PathElems) (u u' : Value),
      Read v Q₁ u → u.resLoanFlag = some (r, false) → Read root' Q₁' u' →
      u'.resLoanFlag = some (r, true) → False)
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hr : EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hpin : Ω'.PinnablePath α₀ π') (_hα₀ : α₀ ∈ Ω'.hidden) :
    ∃ (π₀ : Path) (α₁ : Option Lifetime) (τ_p₁ : BC.Ty) (w₁ : Value),
      EnvRead Ω π₀ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p₁ w₁) ∧ Ω.PinnablePath α₀ π₀ := by
  obtain ⟨pos, P'⟩ := π'
  obtain ⟨x, root', hb', hal'⟩ := hpin
  obtain ⟨⟨b, v⟩, hsb, hret⟩ := BindingRetargets.getElem?_target hbindings.forall₂ hb'
  obtain ⟨hbind, -, hsub, -⟩ := hret
  simp only at hbind
  subst hbind
  have hrd : Read root' P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        have hl' : Ω'.lookup pos = some root' := by simp [Env.lookup, hb']
        rw [hl'] at hl
        cases hl
        exact hrd
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hvl : v.VmlLive (Env.hctx Γ Ω) :=
    VmlLive.of_allValidLifetimes (hwal.allLive _ (List.mem_of_getElem? hsb))
  have hc : Ω.chain α₀ = Ω'.chain α₀ :=
    Env.chain_congr hbindings.hidden_eq.symm hbindings.anchors_eq.symm α₀
  obtain ⟨P, α₁, τ₁, w, hrP, hpP, hrl⟩ :=
    (hsub.pinOriginW (fun η => η = α₀ ∨ η ∈ Ω'.chain α₀) hvl).2 P' ℓ α₀ α τ_p_0 τ_p w' hrd
      (fun P₁ e P₂ u hP hu hb => hal' P₁ e P₂ u hP hu hb.1)
  have hkeep := hkeep₀ pos _ v root' hsb hb'
  refine ⟨⟨pos, P⟩, α₁, τ₁, w, .base (by simp [Env.lookup, hsb]) hrP, x, v, hsb, ?_⟩
  intro P₁ e P₂ u hP hu hblk
  rw [hc] at hblk
  by_cases hid : u.resLoanId = none
  · exact hpP P₁ e P₂ u hP hu ⟨hblk, hid⟩
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
    obtain ⟨Q₁, e', Q₂, u', hQ, hu', hr'⟩ := hrl r ⟨P₁, e, P₂, u, hP, hu, hr⟩
    exact hkeep r P₁ Q₁ u u' hu (Value.resLoanFlag_of_pinBlocks hr hblk) hu'
      (Value.resLoanFlag_of_not_pinBlocks hr' (hal' Q₁ e' Q₂ u' hQ hu'))

/-- A retargeting that keeps the unreserved loans (`BindingsResKept`) never reserves again an
    unreserved loan: an unreserved loan of the source is an unreserved loan of the target, and
    the target's loans are unique (`RetargetedBindings.wellFormedAndLive`). -/
theorem RetargetedBindings.keep_of_resKept {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω) (hres : BindingsResKept Ω.bindings Ω'.bindings) :
    ∀ (pos : Nat) (b : Binder) (v root' : Value), Ω.bindings[pos]? = some (b, v) →
      Ω'.bindings[pos]? = some (b, root') → ∀ (r : LoanId) (Q₁ Q₁' : PathElems) (u u' : Value),
      Read v Q₁ u → u.resLoanFlag = some (r, false) → Read root' Q₁' u' →
      u'.resLoanFlag = some (r, true) → False := by
  intro pos b v root' hsb hb' r Q₁ Q₁' u u' hu hf hu' hf'
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hwf := (hconsΩ₀ ▸ hinv.core.wellFormedAndLive).mono_allowDead
  have hhw : Env.HiddenWf Γ Ω := hconsΩ₀ ▸ hinv.hiddenWf
  obtain ⟨-, hval, -⟩ := hbindings.hiddenWf_selfref hhw
  have hval' : Env.AllValidLifetimes Γ ⟨Ω'.elems, Ω.upConstraints⟩ := fun p hp =>
    Value.AllValidLifetimes.hctx_iff.mpr
      ((Value.AllValidLifetimes.hctx_iff (Ω := Ω')).mp (hval p hp))
  have hwf' := RetargetedBindings.wellFormedAndLive (Ω' := ⟨Ω'.elems, Ω.upConstraints⟩) hD hwf hbindings hval' rfl
  have hrk : v.ResKept root' := hres.get hsb hb'
  obtain ⟨Q₂, u₂, hu₂, hf₂⟩ :=
    Value.exists_read_of_mem_resFalseLoans root' (hrk r (Read.mem_resFalseLoans hu hf))
  have hl' : (⟨Ω'.elems, Ω.upConstraints⟩ : Env).lookup pos = some root' := by
    change Option.map Prod.snd Ω'.bindings[pos]? = some root'
    simp [hb']
  have heq := hwf'.loanUnique (EnvRead.base (π := ⟨pos, Q₂⟩) hl' hu₂)
    (EnvRead.base (π := ⟨pos, Q₁'⟩) hl' hu') (Value.loanId_of_resLoanFlag hf₂)
    (Value.loanId_of_resLoanFlag hf')
  have hQ : Q₁' = Q₂ := congrArg Path.projs heq
  subst hQ
  obtain rfl := Read.det hu' hu₂
  rw [hf'] at hf₂
  simp at hf₂

/-- `RetargetedBindings.pinOrigin` for a retargeting that keeps the unreserved loans. -/
theorem RetargetedBindings.pinOrigin_res {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω) (hres : BindingsResKept Ω.bindings Ω'.bindings)
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hr : EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hpin : Ω'.PinnablePath α₀ π') (hα₀ : α₀ ∈ Ω'.hidden) :
    ∃ (π₀ : Path) (α₁ : Option Lifetime) (τ_p₁ : BC.Ty) (w₁ : Value),
      EnvRead Ω π₀ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p₁ w₁) ∧ Ω.PinnablePath α₀ π₀ :=
  hbindings.pinOrigin_of_keep hinv (hbindings.keep_of_resKept hinv hres) hr hpin hα₀

/-- `RetargetedBindings.hiddenPinned2` for a retargeting that keeps the unreserved loans. -/
theorem RetargetedBindings.hiddenPinned2_res {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω) (hres : BindingsResKept Ω.bindings Ω'.bindings) :
    Ω'.HiddenPinned2 Γ :=
  (show Ω.HiddenPinned2 Γ by simpa only [Env.consAnonList_nil] using hinv.hiddenPinned2.real).transport
    (fun _ _ _ _ _ _ _ hr hpin hα => hbindings.pinOrigin_res hinv hres hr hpin hα)
    (fun a ha => hbindings.hidden_eq ▸ ha)
    (Env.prot_congr rfl hbindings.hidden_eq.symm hbindings.anchors_eq.symm).subset

/-- `CurHiddenPinned2V` across a retargeting keeping unreserved loans and views (`BindingsViewKept`). -/
theorem RetargetedBindings.curHiddenPinned2V_res {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hres : BindingsResKept Ω.bindings Ω'.bindings)
    (hvk : BindingsViewKept (Env.hctx Γ Ω) Ω.bindings Ω'.bindings)
    (hview : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings → ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden) :
    Env.CurHiddenPinned2V Γ Ω' := by
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := hconsΩ₀ ▸ hinv.core.wellFormedAndLive
  have hp2V₀ : Env.CurHiddenPinned2V Γ Ω := hconsΩ₀ ▸ hinv.curHiddenPinned2V
  refine hp2V₀.transport ?_ (fun a ha => hbindings.hidden_eq ▸ ha)
    (Env.prot_congr rfl hbindings.hidden_eq.symm hbindings.anchors_eq.symm).subset
  rintro ⟨pos, P'⟩ ℓ α₀ a τ_p_0 τ_p w' hr hnotcur ⟨x, root', hb', hal'⟩ ha'
  have haΩ : a ∈ Ω.hidden := hbindings.hidden_eq ▸ ha'
  have hrd : Read root' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        have hlk : Ω'.lookup pos = some root' := by simp [Env.lookup, hb']
        rw [Option.some.inj (hl.symm.trans hlk)] at hrd
        exact hrd
  obtain ⟨⟨b₀, v⟩, hsb, hb, -, hsub, -, -, -⟩ := BindingRetargets.getElem?_target hbindings.forall₂ hb'
  simp only at hb
  subst hb
  have hvl : v.VmlLive (Env.hctx Γ Ω) :=
    VmlLive.of_allValidLifetimes (hwal.allLive _ (List.mem_of_getElem? hsb))
  have hc : Ω.chain a = Ω'.chain a :=
    Env.chain_congr hbindings.hidden_eq.symm hbindings.anchors_eq.symm a
  -- Step 1: `ViewKept` yields a source borrow with the same loan `ℓ` and live view `some a`.
  obtain ⟨P₁, w₁, hrP₁⟩ : ∃ P₁ w₁, Read v P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) := by
    rcases hvk.get hsb hb' hvl P' ℓ α₀ a τ_p_0 τ_p w' hrd with
      ⟨P, w, hrP, -⟩ | hfb | hrf | ho
    · exact ⟨P, w, hrP⟩
    · obtain ⟨Q, e, R, u, hP', hu, hfb⟩ := hfb
      exfalso
      refine hal' Q e R u hP' hu ?_
      cases u with
      | bot o _ =>
          cases o with
          | none => simp [Value.IsForgetBlocker] at hfb
          | some _ => trivial
      | deadMutBorrow _ _ _ _ _ o =>
          cases o with
          | none => simp [Value.IsForgetBlocker] at hfb
          | some _ => trivial
      | deadShrBorrow _ _ _ o =>
          cases o with
          | none => simp [Value.IsForgetBlocker] at hfb
          | some _ => trivial
      | virtualMutLoan | cyclicResLoan => trivial
      | _ => simp [Value.IsForgetBlocker] at hfb
    · obtain ⟨Q, e, R, u, r, hP', hu, hf⟩ := hrf
      exfalso
      refine hal' Q e R u hP' hu ?_
      cases u with
      | resLoan res =>
          simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨-, rfl⟩ := hf
          trivial
      | _ => simp [Value.resLoanFlag] at hf
    · exact absurd haΩ (hview x root' (List.mem_of_getElem? hb') a (Value.InOpenBC.mem_toBC hrd ho))
  -- Step 2: `pinOriginW` yields a pinnable source borrow with the same loan `ℓ`.
  obtain ⟨P₂, α₁, τ₁, w₂, hrP₂, hpP₂, hrl⟩ :=
    (hsub.pinOriginW (fun η => η = a ∨ η ∈ Ω'.chain a) hvl).2 P' ℓ α₀ (some a) τ_p_0 τ_p w' hrd
      (fun Q₁ e Q₂ u hP hu hb => hal' Q₁ e Q₂ u hP hu hb.1)
  have hkeep := hbindings.keep_of_resKept hinv hres pos _ v root' hsb hb'
  have hpin₂ : Ω.PinnablePath a ⟨pos, P₂⟩ := by
    refine ⟨x, v, hsb, fun Q₁ e Q₂ u hP hu hblk => ?_⟩
    rw [hc] at hblk
    by_cases hid : u.resLoanId = none
    · exact hpP₂ Q₁ e Q₂ u hP hu ⟨hblk, hid⟩
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
      obtain ⟨R₁, e', R₂, u', hR, hu', hr'⟩ := hrl r ⟨Q₁, e, Q₂, u, hP, hu, hr⟩
      exact hkeep r Q₁ R₁ u u' hu (Value.resLoanFlag_of_pinBlocks hr hblk) hu'
        (Value.resLoanFlag_of_not_pinBlocks hr' (hal' R₁ e' R₂ u' hR hu'))
  -- Step 3: `borrowUnique` identifies the two source borrows, so `α₁ = some a`.
  have hr₁ : EnvRead Ω ⟨pos, P₁⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) :=
    .base (by simp [Env.lookup, hsb]) hrP₁
  have hr₂ : EnvRead Ω ⟨pos, P₂⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₂) :=
    .base (by simp [Env.lookup, hsb]) hrP₂
  have hpath := hwal.toWellFormed.borrowUnique hr₁ hr₂ rfl rfl
  have hPeq : P₁ = P₂ := (congrArg Path.projs hpath).symm
  subst hPeq
  have hcur₀ : ¬ Ω.OutsideCurFrame ⟨pos, P₁⟩ := by
    intro hout
    apply hnotcur
    unfold Env.OutsideCurFrame at hout ⊢
    change Ω'.curFrame.bindings.length ≤ pos
    rw [hcur]
    exact hout
  exact ⟨⟨pos, P₁⟩, ℓ, α₀, τ_p_0, τ_p, w₁, hr₁, hcur₀, hpin₂⟩

/-- `RetargetedBindings.exposed_prot` for a retargeting that keeps the unreserved loans. -/
theorem RetargetedBindings.exposed_prot_res {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω) (hres : BindingsResKept Ω.bindings Ω'.bindings)
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hr : EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) (hvis : Ω'.VisiblePath π')
    (hα₀ : α₀ ∈ Ω'.hidden) : α₀ ∈ Env.prot Γ Ω' := by
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  obtain ⟨x, v', htgt, hva⟩ := hvis
  obtain ⟨_, _, hret⟩ := BindingRetargets.getElem?_target hbindings.forall₂ htgt
  have hcl : v'.UnfoldedClean := UnfoldedClean.of_wellFormed hD hret.2.2.2.2.1
  exact hbindings.hiddenPinned2_res hinv hres π' ℓ α₀ α τ_p_0 τ_p w' hr
    ⟨x, v', htgt, hva.pinnableAlong hcl⟩ hα₀

/-- **The kill-step of a borrow below a forgettable context of a retargeting target** (the
    hypothesis `hfc` of `RetargetedBindings.residualKillStepsOn`). A mutable borrow, with a
    hidden, unprotected initial lifetime, of an anonymous binding of the target or below a
    bottom, a virtual mutable loan, a cyclic reserved loan or a reserved loan that is not
    reserved, has its kill-step at its current lifetime. Proved by
    `RetargetedBindings.forgetContextKillSteps` (`Forgettable.killStep_or_pinnedAnchored`,
    `Reorg/KillStepAnchored.lean`) from the context's local WF, except below an anchored fold with
    a live anchor below a pinned mutable borrow (G-7,
    `RetargetedBindings.ForgetContextPinnedAnchored`); `reports/bc3-migrate-P2.md` Rounds 59, 68. -/
def RetargetedBindings.ForgetContextKillSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∀ (pos : Nat) (b : Binder) (v' : Value), Ω'.bindings[pos]? = some (b, v') →
    ∀ (P' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w' : Value), Read v' P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      (α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
        ∃ a, α = some a ∧ a ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω') →
      (b = .anon ∨ v'.ForgetBlockedAlong P' ∨
        ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (u : Value) (r : LoanId),
          P' = Q ++ e :: R ∧ Read v' Q u ∧ u.resLoanFlag = some (r, false)) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w' τ_p

/-- **The pinned anchored residue of `RetargetedBindings.ForgetContextKillSteps`** (G-7;
    `reports/bc3-assess-g7.md` §3.1(c)): the kill-step of a borrow of
    `RetargetedBindings.ForgetContextKillSteps` that lies below an anchored fold whose anchor is live
    in `Γ^Ω`, itself below the content of a pinned mutable borrow of the binding with no bottom
    between them (`Value.PinnedAnchoredAt`). Every other anchored fold is crossed by
    `Forgettable.killStep_or_pinnedAnchored`: in `Γ^Ω` its field context is `Γ^Ω`
    (`Value.AnchorClosed.extend_eq`), and below a cyclic mutable borrow its anchor is dead
    (`anchors_contained`). Open: neither proved nor refuted (no counterexample known); left open
    only in `RetargetedBindings.forgetContextKillSteps'`. -/
def RetargetedBindings.ForgetContextPinnedAnchored (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∀ (pos : Nat) (b : Binder) (v' : Value), Ω'.bindings[pos]? = some (b, v') →
    ∀ (P' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w' : Value), Read v' P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      (α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
        ∃ a, α = some a ∧ a ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω') →
      (b = .anon ∨ v'.ForgetBlockedAlong P' ∨
        ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (u : Value) (r : LoanId),
          P' = Q ++ e :: R ∧ Read v' Q u ∧ u.resLoanFlag = some (r, false)) →
      (∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
        P' = Q ++ e :: R ∧ Read v' Q y ∧ y.childAt e = some d ∧
          Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
          Value.PinnedAnchoredAt (Env.hctx Γ Ω) v' Q y) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w' τ_p

/-- The child of a forgettable context node (`Value.IsForgetBlocker`, or a reserved loan that is
    not reserved) is its content. -/
private theorem Value.forgetContext_child {u c : Value} {e : PathElem} (hc : u.childAt e = some c)
    (hb : u.IsForgetBlocker ∨ ∃ r, u.resLoanFlag = some (r, false)) :
    (∃ α₀ α τ_f τs, u = .virtualMutLoan α₀ α c τ_f τs) ∨
      (∃ ℓ α₀ α τ_p vis β₀ β τ_f τs, u = .resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f τs) ∨
      (∃ vis ℓ Α_c β₀ β τ_f τs, u = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) ∨
      (∃ τ, u = .bot (some c) τ) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c, u = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c)) ∨
      (∃ α τ₀ τ, u = .deadShrBorrow α τ₀ τ (some c)) := by
  cases u with
  | virtualMutLoan α₀ α v τ_f τs =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | loan => ?_
      simp [Value.childAt] at hc
      subst hc
      exact .inl ⟨_, _, _, _, rfl⟩
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      cases res with
      | true => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | false =>
          cases e with
          | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
          | loan => ?_
          simp [Value.childAt] at hc
          subst hc
          exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | loan => ?_
      simp [Value.childAt] at hc
      subst hc
      exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))
  | bot o τ =>
      cases o with
      | none => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | some v =>
          cases e with
          | deref | loan | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
          | bot => ?_
          simp [Value.childAt] at hc
          subst hc
          exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
      cases o with
      | none => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | some v =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))
          | _ => simp [Value.childAt] at hc
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | some v =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩))))
          | _ => simp [Value.childAt] at hc
  | _ => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb

/-- **`RetargetedBindings.ForgetContextKillSteps`, except below a pinned anchored fold**
    (`reports/bc3-hcs-design-v17.md` R19.3; `reports/bc3-assess-g7.md` §3.1): the context (an
    anonymous binding, by `Env.AnonDroppable`; the content of a `⊥`, a virtual mutable loan, a
    cyclic reserved loan or a reserved loan that is not reserved, by its local WF) is forgettable,
    so `Forgettable.killStep_or_pinnedAnchored` (the binding is anchor-closed in `Γ^Ω` and has
    contained fold anchors) gives the kill-step, or a var payload (frozen, while `α₀` is hidden and
    unprotected), or an anchored fold with a live anchor below a pinned mutable borrow (`hanch`,
    G-7). -/
theorem RetargetedBindings.forgetContextKillSteps (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω) (hcont : Env.AnchorsContained Γ Ω')
    (hanch : RetargetedBindings.ForgetContextPinnedAnchored D Δ Γ Ω Ω')
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    RetargetedBindings.ForgetContextKillSteps D Δ Γ Ω Ω' := by
  intro pos b v' hget P' ℓ α₀ α τ_p_0 τ_p w' hr hsubj hctx
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf := (hconsΩ₀ ▸ hinv.core.wellFormedAndLive).mono_allowDead
  have hhw : Env.HiddenWf Γ Ω := hconsΩ₀ ▸ hinv.hiddenWf
  obtain ⟨hhid, hval, -⟩ := hbindings.hiddenWf_selfref hhw
  have hwf' := hbindings.wellFormedAndLive hD hwf hval hU
  have hmem : (b, v') ∈ Ω'.bindings := List.mem_of_getElem? hget
  have hwfv : v'.WellFormed D Δ (Env.hctx Γ Ω) ∅ false := by
    rw [← hbindings.hctx_eq hU]
    exact hwf'.bindingsWf _ hmem
  have hlv : ∀ {Q : PathElems} {c : Value}, Read v' Q c →
      ∀ η ∈ c.hidden, η ∈ (Env.hctx Γ Ω).live := fun hQ η hη => by
    rw [Env.hctx_live]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      (hhid η (List.mem_flatMap.mpr ⟨(b, v'), hmem, hQ.hidden_subset η hη⟩)))
  have hnotfrz : ∀ z, z ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' → z ∉ (Env.hctx Γ Ω).frozen := by
    intro z hz hf
    have hzΩ : z ∈ Ω.hidden := hhid z (List.mem_toFinset.mp (Finset.mem_sdiff.mp hz).1)
    rw [Env.hctx_frozen] at hf
    rcases Finset.mem_union.mp hf with hf | hf
    · have hm : z ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzΩ,
          BC.LftCtx.live_sub_lifetimes _ z (Γ.frozenLive hf)⟩
      rw [hhw.2.1] at hm
      exact Finset.notMem_empty z hm
    · have hp : z ∈ Env.prot Γ Ω' :=
        (Env.prot_congr_perm (Ω := Ω) (Ω' := Ω') rfl
          fun p => by rw [hbindings.anchors_eq]).subset (Env.frz_subset_prot Γ Ω hf)
      exact (Finset.mem_sdiff.mp hz).2 hp
  have hcv : v'.AnchorsContained (Env.hctx Γ Ω) := by
    have h := hcont b v' hmem
    rwa [hbindings.hctx_eq hU] at h
  have hacl : v'.AnchorClosed (Env.hctx Γ Ω) := by
    have h := Env.anchorClosed_of_mem (Γ := Γ) hmem
    rwa [hbindings.hctx_eq hU] at h
  have hforget : ∀ {Q R : PathElems} {c : Value}, Read v' Q c →
      (∃ Α inside, Forgettable D Δ (Env.hctx Γ Ω) Α inside c) →
      Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → P' = Q ++ R →
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w' τ_p := by
    intro Q R c hQ hf hR hP
    rcases Forgettable.killStep_or_pinnedAnchored hD hwfv (hlv (Q := []) (.base rfl rfl)) hacl hcv
        hQ (.inl hf) hR with
      hk | ⟨Q', e, R', y, d, hP', hy, hyd, hdR, ⟨name, rfl⟩ | hpin⟩
    · exact hk
    · obtain ⟨Α'', hwfy⟩ := hwfv.read hy hD
      obtain ⟨τ, -, -, -, hfz, -⟩ := hwfy
      obtain ⟨hfr, hfrα, -⟩ := Value.Frozen.read hfz hdR
      rcases hsubj with hsubα₀ | ⟨a, rfl, hsuba⟩
      · exact absurd hfr (hnotfrz α₀ hsubα₀)
      · exact absurd hfrα (hnotfrz a hsuba)
    · exact hanch pos b v' hget P' ℓ α₀ α τ_p_0 τ_p w' hr hsubj hctx
        ⟨Q', e, R', y, d, hP.trans hP', hy, hyd, hdR, hpin⟩
  have hblk : ∀ {Q : PathElems} {e : PathElem} {R : PathElems} {u : Value},
      P' = Q ++ e :: R → Read v' Q u →
      (u.IsForgetBlocker ∨ ∃ r, u.resLoanFlag = some (r, false)) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w' τ_p := by
    intro Q e R u hP hu hb
    subst hP
    obtain ⟨u', hu', huR⟩ := Read.split hr
    obtain rfl := Read.det hu hu'
    obtain ⟨c, huc, hcR⟩ := Read.cons_iff.mp huR
    obtain ⟨Α', hwfu⟩ := hwfv.read hu hD
    have hQc : Read v' (Q ++ [e]) c := hu.append (Read.cons_iff.mpr ⟨c, huc, .base rfl rfl⟩)
    have hP : Q ++ e :: R = (Q ++ [e]) ++ R := by simp
    rcases Value.forgetContext_child huc hb with ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact hforget hQc ⟨_, _, hwfu.2.2.2.2.1⟩ hcR hP
    · exact hforget hQc ⟨_, _, (hwfu.2.2.2.2.2.2.2.1 rfl).2.2⟩ hcR hP
    · exact hforget hQc ⟨_, _, hwfu.2.2.2.2.1⟩ hcR hP
    · exact hforget hQc ⟨_, _, hwfu.1⟩ hcR hP
    · obtain ⟨-, -, -, -, -, -, -, hfc, -⟩ := hwfu
      exact hforget hQc ⟨_, _, hfc⟩ hcR hP
    · obtain ⟨-, -, -, -, hfc, -⟩ := hwfu
      exact hforget hQc ⟨_, _, hfc⟩ hcR hP
  rcases hctx with rfl | ⟨Q, e, R, u, hP, hu, hb⟩ | ⟨Q, e, R, u, r, hP, hu, hrl⟩
  · exact hforget (Q := []) (.base rfl rfl)
      ⟨_, _, BindingRetargets.anonDroppable hbindings.forall₂
        (fun hm hb => hconsΩ₀ ▸ hinv.core.anonDroppable hm hb) hmem rfl⟩ hr rfl
  · exact hblk hP hu (.inl hb)
  · exact hblk hP hu (.inr ⟨r, hrl⟩)

/-- The bindings outside the current frame of a retargeting that keeps them
    (`Env.OuterBindingsKept`) are those of the source. -/
theorem RetargetedBindings.getElem?_of_outerBindingsKept {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (houter : Env.OuterBindingsKept Ω Ω') {i : Nat} (hi : Ω.curFrame.bindings.length ≤ i) :
    Ω'.bindings[i]? = Ω.bindings[i]? := by
  cases htgt : Ω'.bindings[i]? with
  | none =>
      rw [List.getElem?_eq_none_iff] at htgt
      rw [← hbindings.forall₂.length_eq] at htgt
      exact (List.getElem?_eq_none_iff.mpr htgt).symm
  | some p =>
      obtain ⟨b, v'⟩ := p
      obtain ⟨⟨b₀, v⟩, hsrc, hb, -⟩ := BindingRetargets.getElem?_target hbindings.forall₂ htgt
      simp only at hb
      subst hb
      rw [hsrc, houter i b₀ v v' hi hsrc htgt]

/-- **The outer named bindings of a retarget come from the source's** (field `out` of
    `Env.RetargetFacts`, round m166A): each outer named binding of the target has a source binding
    of the same name in the source's outer frames with its BC view and initial lifetimes, and the
    peeled per-root form of `outer_anchor` steps from it (`Value.AnchStep_m155I`). -/
def Env.RetargetOut_m166A (Ω Ω' : Env) : Prop :=
  ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
    ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
      v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts ∧ v.AnchStep_m155I v'

/-- The lifetime half of `Env.RetargetOut_m166A` (the `hout` of `Env.OuterPinned.outerFacts`). -/
theorem Env.RetargetOut_m166A.lfts {Ω Ω' : Env} (h : Env.RetargetOut_m166A Ω Ω') :
    ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts :=
  fun x v' hm => by
    obtain ⟨v, hv, hsub, -⟩ := h x v' hm
    exact ⟨v, hv, hsub⟩

/-- `Env.RetargetOut_m166A` when the outer named bindings of the target are those of the source. -/
theorem Env.RetargetOut_m166A.of_outFrames {Ω Ω' : Env}
    (h : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings) : Env.RetargetOut_m166A Ω Ω' :=
  fun _ v' hm => ⟨v', h _ hm, subset_rfl, .refl v'⟩

/-- `Env.RetargetOut_m166A` of a one-binding update whose new value has fewer BC-view and initial
    lifetimes, with the per-root step when the binding is outer. -/
theorem Env.RetargetOut_m166A.update {Ω : Env} {i : Nat} {old out : Value}
    (hl : Ω.lookup i = some old)
    (hlft : out.toBC.lifetimes ∪ out.initLfts ⊆ old.toBC.lifetimes ∪ old.initLfts)
    (hanch : Ω.curFrame.bindings.length ≤ i → old.AnchStep_m155I out) :
    Env.RetargetOut_m166A Ω (Ω.update i out) := by
  by_cases hi : i < Ω.curFrame.bindings.length
  · exact Env.RetargetOut_m166A.of_outFrames fun p hp => by
      rwa [Env.outFrames_bindings_update_of_lt Ω i out hi] at hp
  · intro y v' hm
    rcases Env.mem_outFrames_bindings_update Ω i out _ hm with hm | ⟨hv, w, hmw, hlw⟩
    · exact ⟨v', hm, subset_rfl, .refl v'⟩
    · have hw : w = old := Option.some.inj (hlw.symm.trans hl)
      subst hw
      simp only at hv
      subst hv
      exact ⟨w, hmw, hlft, hanch (Nat.not_lt.mp hi)⟩

/-- `outer_anchor` (stored form) across any retargeting (round m151D; no row since round m166A):
    every outer named binding of the target steps from a source binding of the same name
    (`Env.RetargetOut_m166A`), against `outer_frozen` of the target binding. -/
theorem RetargetedBindings.outerAnchOut_m166A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hout : Env.RetargetOut_m166A Ω Ω')
    (hfrozen' : Env.OuterFrozen Γ Ω') (h : Env.OuterAnchStoredP_m155I Γ Ω)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.OuterAnchStoredP_m155I Γ Ω' := by
  intro x v' hm
  obtain ⟨v, hv, -, hstep⟩ := hout x v' hm
  rw [hbindings.hctx_eq hU]
  exact hstep _ (by rw [← hbindings.hctx_eq hU]; exact hfrozen' x v' hm) (h x v hv)

/-- `outer_anchor` (stored form) across a retargeting that keeps the outer bindings (round m151D):
    the outer named roots are those of the source, and `Γ^Ω` is kept. -/
theorem RetargetedBindings.outerAnch_m151D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (houter : Env.OuterBindingsKept Ω Ω')
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (h : Env.OuterAnchStoredP_m155I Γ Ω)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) : Env.OuterAnchStoredP_m155I Γ Ω' :=
  h.of_outFrames_le (fun p hp => by
      obtain ⟨i, hi, hget⟩ := Env.mem_outFrames_bindings_iff_m151D.mp hp
      rw [hcur] at hi
      exact Env.mem_outFrames_bindings_iff_m151D.mpr
        ⟨i, hi, by rw [← hbindings.getElem?_of_outerBindingsKept houter hi]; exact hget⟩)
    (by rw [hbindings.hctx_eq hU])

/-- **The outer-class kill-steps of the re-derived bindings** (`reports/bc3-hcs-design-v17.md`
    R24.2, hypothesis of `RetargetedBindings.residualKillStepsOn`): the `frozen_kill_steps`
    obligations of a residual borrow of the target with `α₀` not hidden, at a position outside
    the current frame in a binding of `S`. A re-derived outer binding keeps them only for
    promise-preserving producers (`RetargetedBindings.OuterClassKillStepsOn.of_keptFrom`) or
    layout-equivalent stored types (R19.2); they are vacuous when `S` lies in the current frame
    (`RetargetedBindings.OuterClassKillStepsOn.of_curFrame`). -/
def RetargetedBindings.OuterClassKillStepsOn (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) (S : Finset Nat) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w' : Value), π'.pos ∈ S → Ω'.OutsideCurFrame π' →
    EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
    α₀ ∉ Ω'.hidden.toFinset →
    Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
    (α₀ ∉ Γ.frozen → (¬ Ω'.InsideFoldedHidingChain π' α₀) →
      (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
          HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) ∧
    (∀ a, α = some a → a ∉ Ω'.hidden.toFinset → (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p)

/-- `RetargetedBindings.OuterClassKillStepsOn` is vacuous for a set of current-frame bindings. -/
theorem RetargetedBindings.OuterClassKillStepsOn.of_curFrame {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {S : Finset Nat}
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hS : ∀ i ∈ S, i < Ω.curFrame.bindings.length) :
    RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' S := by
  intro π' _ _ _ _ _ _ hpos hout
  unfold Env.OutsideCurFrame at hout
  have := hS _ hpos
  omega

/-- **One borrow kept from the source keeps its outer-class kill-steps**: the per-borrow body of
    `RetargetedBindings.OuterClassKillStepsOn.of_keptFrom` (the source's FKS v1 and v2 transport
    to a borrow `Env.KeptFrom` the source). -/
theorem RetargetedBindings.outerClass_of_keptFrom1 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hout : Ω'.OutsideCurFrame π') (hα₀ : α₀ ∉ Ω'.hidden.toFinset)
    (hk : Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    (α₀ ∉ Γ.frozen → (¬ Ω'.InsideFoldedHidingChain π' α₀) →
      (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
          HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) ∧
    (∀ a, α = some a → a ∉ Ω'.hidden.toFinset → (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p) := by
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [hbindings.hctx_eq hU]
    exact BC.Ctx.Le.refl _
  obtain ⟨hhid, -, -⟩ := hbindings.hiddenWf_selfref (hconsΩ₀ ▸ hinv.hiddenWf)
  refine ⟨fun hfr hex => (show Env.FrozenKillStepsV1 D Δ Γ Ω from
      hconsΩ₀ ▸ hinv.frozenKillSteps.1).of_keptFrom hhid hbindings.anchors_eq hle hcur
      (.inr ⟨hout, fun hm => (Finset.mem_union.mp hm).elim hfr hα₀⟩) hex hk,
    fun a ha hαh hfr => ?_⟩
  subst ha
  obtain ⟨b, v, v', hsrc, -, P, w, hrP, hnP, hwP, -, -⟩ := hk
  change w.toBC = w'.toBC at hwP
  have hv2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real
    simpa only [Env.consAnonList_nil] using h.1
  have hnvis : ¬ Ω.VisiblePath ⟨π'.pos, P⟩ := by
    rintro ⟨x, u, hu, hvu⟩
    change Ω.bindings[π'.pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    rcases hnP with hn | hn
    · cases hn
    · exact hn hvu
  have hpos₀ : Ω.curFrame.bindings.length ≤ π'.pos := by
    unfold Env.OutsideCurFrame at hout
    rw [hcur] at hout
    exact hout
  have hk₀ := hv2.2 ⟨π'.pos, P⟩ ℓ α₀ a τ_p_0 τ_p w
    ⟨.base (by simp [Env.lookup, hsrc]) hrP, hnvis, hpos₀,
      by rwa [← hbindings.hidden_eq], by rwa [← hbindings.hidden_eq], hfr⟩
  rw [hbindings.hctx_eq hU]
  unfold HasType at hk₀ ⊢
  rwa [hwP] at hk₀

/-- `RetargetedBindings.OuterClassKillStepsOn` for promise-preserving producers: every residual
    outer-class borrow of a binding of `S` is kept, with its signature, from an invisible source
    borrow (`Env.KeptFrom`), whose source `frozen_kill_steps` (v1 and v2) transport. -/
theorem RetargetedBindings.OuterClassKillStepsOn.of_keptFrom {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {S : Finset Nat}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hkept : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), π'.pos ∈ S → Ω'.OutsideCurFrame π' →
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      α₀ ∉ Ω'.hidden.toFinset →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' S :=
  fun π' ℓ α₀ α τ_p_0 τ_p w' hpos hout hr hnv hα₀ hkres =>
    RetargetedBindings.outerClass_of_keptFrom1 hbindings hinv hcur hout hα₀
      (hkept π' ℓ α₀ α τ_p_0 τ_p w' hpos hout hr hnv hα₀ hkres) hU

/-- **The residual kill-steps of a retargeting from a `sim_inv` source on a set `S` of re-derived
    bindings** (the `(R)` half of the former false lemma `pinFacts_selfref`;
    `reports/bc3-hcs-design-v17.md` §4 lemma 4, G-1, R3, R24.2). Outside `S` the bindings are
    unchanged (`hrest`), so the borrow is kept. In a binding of `S`, the outer class is
    `RetargetedBindings.OuterClassKillStepsOn`, and for the current class the positional origin
    of the borrow (`Subtype.mbOrigin`) gives:
    - a kept borrow: the source's `frozen_kill_steps`, or, at a position BC sees in a named
      binding, a contradiction with the source's L7.2;
    - a re-derived borrow at a weakly pinnable source position: a contradiction with the
      source's L7.2, unless it lies in a reserved loan made inactive, a forgettable context;
    - a forgettable context of the target: `hfc` (`RetargetedBindings.forgetContextKillSteps'`);
    - a folded value hiding `α₀` or its chain: exempt (the premise `¬ IFHC`), whether the borrow
      is live or dead.
    The live form at a position inside a folded value not hiding `α₀` is excluded by F-7 and the
    target's L7.2. The subtyping of the bindings of `S` is `hbindings`'. -/
theorem RetargetedBindings.residualKillStepsOnFH {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (S : Finset Nat)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hrest : ∀ i ∉ S, Ω'.bindings[i]? = Ω.bindings[i]?)
    (hresS : ∀ i ∈ S, ∀ q q', Ω.bindings[i]? = some q → Ω'.bindings[i]? = some q' →
      q.2.ResKept q'.2)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' S)
    (hfc : RetargetedBindings.ForgetContextKillSteps D Δ Γ Ω Ω')
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      ((α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
          (Ω'.OutsideCurFrame π' ∧ α₀ ∉ Γ.frozen ∪ Ω'.hidden.toFinset)) →
        (¬ Ω'.InsideFoldedHidingChain π' α₀) →
        (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
            HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
          (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) ∧
      (∀ a, α = some a → Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset →
        a ∉ Ω'.hidden.toFinset → (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
        HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p) := by
  intro π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hkres
  have hres : BindingsResKept Ω.bindings Ω'.bindings := by
    refine List.forall₂_iff_get.mpr ⟨hbindings.forall₂.length_eq, fun i h₁ h₂ => ?_⟩
    have hs : Ω.bindings[i]? = some (Ω.bindings.get ⟨i, h₁⟩) := by simp
    have ht : Ω'.bindings[i]? = some (Ω'.bindings.get ⟨i, h₂⟩) := by simp
    by_cases hi : i ∈ S
    · exact hresS i hi _ _ hs ht
    · rw [hrest i hi, hs, Option.some.injEq] at ht
      rw [← ht]
      exact fun _ h => h
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hfks : Env.FrozenKillStepsV1 D Δ Γ Ω := hconsΩ₀ ▸ hinv.frozenKillSteps.1
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [hbindings.hctx_eq hU]
    exact BC.Ctx.Le.refl _
  obtain ⟨hhid, -, -⟩ := hbindings.hiddenWf_selfref (hconsΩ₀ ▸ hinv.hiddenWf)
  obtain ⟨pos, P'⟩ := π'
  obtain ⟨b, v', htgt, hrd⟩ : ∃ b v', Ω'.bindings[pos]? = some (b, v') ∧
      Read v' P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        obtain ⟨⟨b, v'⟩, htgt, hv⟩ := Option.map_eq_some_iff.mp hl
        simp only at hv
        subst hv
        exact ⟨b, v', htgt, hrd⟩
  obtain ⟨⟨b₀, v⟩, hsrc, hb, -, hsub, -, hwf', -⟩ :=
    BindingRetargets.getElem?_target hbindings.forall₂ htgt
  simp only at hb
  subst hb
  have hfromKept : Env.KeptFrom Ω Ω' ⟨pos, P'⟩ ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      ((α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
          (Ω'.OutsideCurFrame ⟨pos, P'⟩ ∧ α₀ ∉ Γ.frozen ∪ Ω'.hidden.toFinset)) →
        (¬ Ω'.InsideFoldedHidingChain ⟨pos, P'⟩ α₀) →
        (α = none ∨ Ω'.InsideFoldedNotHiding ⟨pos, P'⟩ α₀ →
            HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
          (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) :=
    fun hk hprem hex => hfks.of_keptFrom hhid hbindings.anchors_eq hle hcur hprem hex hk
  by_cases hS : pos ∉ S
  · -- outside `S`: the binding is unchanged
    have hvv : v' = v := by
      have h := hrest pos hS
      rw [htgt, hsrc, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2
    subst hvv
    have hinvis : b₀ = .anon ∨ ¬ v'.VisibleAlong P' := by
      cases b₀ with
      | anon => exact .inl rfl
      | named x => exact .inr fun hvv => hnv ⟨x, v', htgt, hvv⟩
    have hk : Env.KeptFrom Ω Ω' ⟨pos, P'⟩ ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ :=
      ⟨b₀, v', v', hsrc, htgt, P', w', hrd, hinvis, rfl, fun _ h => h, fun hn => by
        obtain ⟨x, u, hu, hnu⟩ := Env.insideFoldedNotHiding_iff_along.mp hn
        change Ω'.bindings[pos]? = _ at hu
        rw [htgt] at hu
        cases hu
        exact .inr hnu⟩
    refine ⟨hfromKept hk, fun a ha hout hα₀ hαh hfr => ?_⟩
    subst ha
    have hpos : Ω.curFrame.bindings.length ≤ pos := by
      unfold Env.OutsideCurFrame at hout
      rw [hcur] at hout
      exact hout
    have hv2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
      have h := hinv.frozenKillSteps2.real
      simpa only [Env.consAnonList_nil] using h.1
    have hnvis : ¬ Ω.VisiblePath ⟨pos, P'⟩ := by
      rintro ⟨x, u, hu, hvu⟩
      change Ω.bindings[pos]? = _ at hu
      rw [hsrc] at hu
      cases hu
      rcases hinvis with hn | hn
      · cases hn
      · exact hn hvu
    have hk₀ := hv2.2 ⟨pos, P'⟩ ℓ α₀ a τ_p_0 τ_p w'
      ⟨.base (by simp [Env.lookup, hsrc]) hrd, hnvis, hpos,
        by rwa [← hbindings.hidden_eq], by rwa [← hbindings.hidden_eq], hfr⟩
    rw [hbindings.hctx_eq hU]
    exact hk₀
  -- in `S`: the outer class is `houtcls`, the current class is re-derived
  rw [not_not] at hS
  refine ⟨fun hprem hex => ?_, fun a ha hout hα₀ hαh hfr =>
    (houtcls ⟨pos, P'⟩ ℓ α₀ α τ_p_0 τ_p w' hS hout hr hnv hα₀ hkres).2 a ha hαh hfr⟩
  rcases hprem with hsubj | ⟨hout, hfr⟩
  swap
  · exact (houtcls ⟨pos, P'⟩ ℓ α₀ α τ_p_0 τ_p w' hS hout hr hnv
      (fun h => hfr (Finset.mem_union_right _ h)) hkres).1
      (fun h => hfr (Finset.mem_union_left _ h)) hex
  have hp2 : Ω'.HiddenPinned2 Γ := hbindings.hiddenPinned2_res hinv hres
  have hp2₀ : Ω.HiddenPinned2 Γ := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenPinned2.real
  have hcons' : ∀ b v, (b, v) ∈ Ω'.bindings → v.ConsHidesNothing := fun b v hm => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨_, _, hret⟩ := BindingRetargets.getElem?_target hbindings.forall₂ hi
    exact hret.2.2.2.2.1.consHidesNothing hD
  have hnoIFNH : α ≠ none → ¬ Ω'.InsideFoldedNotHiding ⟨pos, P'⟩ α₀ := fun hα hin =>
    absurd hsubj (hp2.not_subject hr (hin.pinnable_of_not_exempt hcons' hex))
  have hα₀ : α₀ ∈ Ω.hidden := by
    rw [← hbindings.hidden_eq]
    exact List.mem_toFinset.mp (Finset.mem_sdiff.mp hsubj).1
  have hPeq : Env.prot Γ Ω = Env.prot Γ Ω' :=
    Env.prot_congr_perm rfl fun p => by rw [hbindings.anchors_eq]
  have hsrcPin : ∀ (x : String) (P : PathElems) (α₁ : Option Lifetime) (τ₁ : BC.Ty)
      (w : Value), Ω.bindings[pos]? = some (.named x, v) →
      Read v P (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w) →
      v.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P → False := fun x P α₁ τ₁ w hx hrP hpP =>
    (Finset.mem_sdiff.mp hsubj).2 (hPeq ▸ hp2₀ ⟨pos, P⟩ ℓ α₀ α₁ τ_p_0 τ₁ w
      (.base (by simp [Env.lookup, hx]) hrP) ⟨x, v, hx, hpP⟩ hα₀)
  have hkeptAt : ∀ (P : PathElems) (w : Value), Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      w.toBC = w'.toBC → (∀ a, v.InsideFoldedHidingAlong P a → v'.InsideFoldedHidingAlong P' a) →
      (α = none ∨ Ω'.InsideFoldedNotHiding ⟨pos, P'⟩ α₀ →
          HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p) := by
    intro P w hrP hwP hH
    by_cases hvis : b₀ = .anon ∨ ¬ v.VisibleAlong P
    · refine hfromKept ⟨b₀, v, v', hsrc, htgt, P, w, hrP, hvis, hwP, hH, fun hin => ?_⟩
        (.inl hsubj) hex
      by_cases hα : α = none
      · exact .inl hα
      · exact absurd hin (hnoIFNH hα)
    · simp only [not_or, not_not] at hvis
      obtain ⟨hnamed, hva⟩ := hvis
      cases b₀ with
      | anon => exact absurd rfl hnamed
      | named x =>
          exact (hsrcPin x P α τ_p w hsrc hrP (hva.pinnableAlong
            (UnfoldedClean.of_wellFormed hD (hwal.mono_allowDead.bindingsWf _
              (List.mem_of_getElem? hsrc))))).elim
  have hforget : (b₀ = .anon ∨ v'.ForgetBlockedAlong P' ∨
      ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (u : Value) (r : LoanId),
        P' = Q ++ e :: R ∧ Read v' Q u ∧ u.resLoanFlag = some (r, false)) →
      (α = none ∨ Ω'.InsideFoldedNotHiding ⟨pos, P'⟩ α₀ →
          HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p) := by
    intro hctx
    have hsk := hfc pos b₀ v' htgt P' ℓ α₀ α τ_p_0 τ_p w' hrd (.inl hsubj) hctx
    obtain ⟨Α', hwm⟩ := hwf'.read hrd hD
    refine ⟨fun hc => ?_, fun _ => HasType.mono (BC.Ctx.Le.kill hle _)
      (hsk.mono (BC.Ctx.Le.kill_le hwm.1))⟩
    by_cases hα : α = none
    · subst hα
      exact HasType.mono hle hsk
    · exact absurd (hc.resolve_left hα) (hnoIFNH hα)
  have hvl : v.VmlLive (Env.hctx Γ Ω) :=
    VmlLive.of_allValidLifetimes (hwal.allLive _ (List.mem_of_getElem? hsrc))
  have hc : Ω.chain α₀ = Ω'.chain α₀ :=
    Env.chain_congr hbindings.hidden_eq.symm hbindings.anchors_eq.symm α₀
  rcases hsub.mbOrigin (fun η => η = α₀ ∨ η ∈ Ω'.chain α₀) hvl P'
      ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ w' hrd rfl with
    ⟨P, w, hrP, hwP, hH, -, -⟩ | ⟨P, α₁, τ₁, w, hrP, hpP, hrl⟩ | hfb | ⟨a, ha, hh⟩
  · exact hkeptAt P w hrP hwP hH
  · cases b₀ with
    | anon => exact hforget (.inl rfl)
    | named x =>
        by_cases hRL : ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u : Value)
            (r : LoanId), P = P₁ ++ e :: P₂ ∧ Read v P₁ u ∧ u.resLoanFlag = some (r, false)
        · obtain ⟨P₁, e, P₂, u, r, hP, hu, hf⟩ := hRL
          have hid : u.resLoanId = some r := by
            cases u with
            | resLoan res =>
                simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hf
                simp [Value.resLoanId, hf.1]
            | _ => simp [Value.resLoanFlag] at hf
          obtain ⟨Q₁, e', Q₂, u', hQ, hu', hr'⟩ := hrl r ⟨P₁, e, P₂, u, hP, hu, hid⟩
          obtain ⟨res', hf'⟩ := Value.resLoanFlag_of_resLoanId hr'
          cases res' with
          | false => exact hforget (.inr (.inr ⟨Q₁, e', Q₂, u', r, hQ, hu', hf'⟩))
          | true =>
              exact (hbindings.keep_of_resKept hinv hres pos _ v v' hsrc htgt r P₁ Q₁ u u'
                hu hf hu' hf').elim
        · refine (hsrcPin x P α₁ τ₁ w hsrc hrP fun P₁ e P₂ u hP hu hblk => ?_).elim
          rw [hc] at hblk
          by_cases hid : u.resLoanId = none
          · exact hpP P₁ e P₂ u hP hu ⟨hblk, hid⟩
          · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
            exact hRL ⟨P₁, e, P₂, u, r, hP, hu, Value.resLoanFlag_of_pinBlocks hr hblk⟩
  · exact hforget (.inr (.inl hfb))
  · refine absurd (Env.InsideFoldedHidingChain.iff_exists.mpr ?_) hex
    rcases ha with rfl | hη
    · exact .inl (Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hh⟩)
    · exact .inr ⟨a, hη, Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hh⟩⟩

/-- `RetargetedBindings.residualKillStepsOnFH` with the bindings of `S` keeping their reserved
    loans (`hder`; its `Value.FoldFieldsKept` half is no longer used). -/
theorem RetargetedBindings.residualKillStepsOn {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (S : Finset Nat)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hrest : ∀ i ∉ S, Ω'.bindings[i]? = Ω.bindings[i]?)
    (hder : ∀ i ∈ S, ∀ q q', Ω.bindings[i]? = some q → Ω'.bindings[i]? = some q' →
      q.2.FoldFieldsKept q'.2 ∧ q.2.ResKept q'.2)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' S)
    (hfc : RetargetedBindings.ForgetContextKillSteps D Δ Γ Ω Ω')
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
      ((α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
          (Ω'.OutsideCurFrame π' ∧ α₀ ∉ Γ.frozen ∪ Ω'.hidden.toFinset)) →
        (¬ Ω'.InsideFoldedHidingChain π' α₀) →
        (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
            HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
          (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) ∧
      (∀ a, α = some a → Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset →
        a ∉ Ω'.hidden.toFinset → (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
        HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p) :=
  hbindings.residualKillStepsOnFH S hinv hcur hrest
    (fun i hi q q' hq hq' => (hder i hi q q' hq hq').2) houtcls hfc hU

/-- **FKS v2 conjunct 2 of the residual borrows on a set `S` of re-derived bindings** (the outer
    view half of `RetargetedBindings.residualKillStepsOn`, which needs neither `hder` nor `hfc`):
    outside `S` the binding is unchanged and the source's FKS v2 transports; in `S` it is
    `RetargetedBindings.OuterClassKillStepsOn`. -/
theorem RetargetedBindings.residualOuterKillStepsOn {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (S : Finset Nat)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hrest : ∀ i ∉ S, Ω'.bindings[i]? = Ω.bindings[i]?)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' S)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset → a ∉ Ω'.hidden.toFinset →
      (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p := by
  intro π' ℓ α₀ a τ_p_0 τ_p w' hr hnv hout hα₀ hαh hfr hkres
  by_cases hS : π'.pos ∈ S
  · exact (houtcls π' ℓ α₀ (some a) τ_p_0 τ_p w' hS hout hr hnv hα₀ hkres).2 a rfl hαh hfr
  obtain ⟨pos, P'⟩ := π'
  obtain ⟨b, v', htgt, hrd⟩ : ∃ b v', Ω'.bindings[pos]? = some (b, v') ∧
      Read v' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        obtain ⟨⟨b, v'⟩, htgt, hv⟩ := Option.map_eq_some_iff.mp hl
        simp only at hv
        subst hv
        exact ⟨b, v', htgt, hrd⟩
  have hsrc : Ω.bindings[pos]? = some (b, v') := by
    rw [← hrest pos hS]
    exact htgt
  have hv2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real
    simpa only [Env.consAnonList_nil] using h.1
  have hnvis : ¬ Ω.VisiblePath ⟨pos, P'⟩ := by
    rintro ⟨x, u, hu, hvu⟩
    change Ω.bindings[pos]? = _ at hu
    rw [hsrc] at hu
    exact hnv ⟨x, u, by rw [htgt, ← hu], hvu⟩
  have hpos : Ω.curFrame.bindings.length ≤ pos := by
    unfold Env.OutsideCurFrame at hout
    rw [hcur] at hout
    exact hout
  have hk₀ := hv2.2 ⟨pos, P'⟩ ℓ α₀ a τ_p_0 τ_p w'
    ⟨.base (by simp [Env.lookup, hsrc]) hrd, hnvis, hpos,
      by rwa [← hbindings.hidden_eq], by rwa [← hbindings.hidden_eq], hfr⟩
  rw [hbindings.hctx_eq hU]
  exact hk₀

/-- The hypotheses `hrest` and `hder` of `RetargetedBindings.residualKillStepsOn` for a
    one-binding update (`S = {i}`). -/
theorem Env.update_residualOn {Ω : Env} {i : Nat} {b : Binder} {old out : Value}
    (hget : Ω.bindings[i]? = some (b, old)) (hff : old.FoldFieldsKept out)
    (hres : old.ResKept out) :
    (∀ j ∉ ({i} : Finset Nat), (Ω.update i out).bindings[j]? = Ω.bindings[j]?) ∧
      ∀ j ∈ ({i} : Finset Nat), ∀ q q', Ω.bindings[j]? = some q →
        (Ω.update i out).bindings[j]? = some q' →
          q.2.FoldFieldsKept q'.2 ∧ q.2.ResKept q'.2 := by
  rw [Env.bindings_update Ω i out hget]
  refine ⟨fun j hj => List.getElem?_set_ne fun h => hj (Finset.mem_singleton.mpr h.symm),
    fun j hj q q' hq hq' => ?_⟩
  rw [Finset.mem_singleton] at hj
  subst hj
  rw [hget, Option.some.injEq] at hq
  have hlt : j < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [List.getElem?_set_self hlt, Option.some.injEq] at hq'
  subst hq hq'
  exact ⟨hff, hres⟩

/-- **The outer-view conjunct of FKS v2 across a retargeting**: kept borrows keep the source's
    kill-step at their current lifetime, borrows of a forgettable content get it from
    Forgettable-MutableBorrow, the residual ones are `hres3`. -/
theorem RetargetedBindings.outerView_of_residual {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hD : D.WellFormed)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hcl : ∀ p ∈ Ω.bindings, p.2.UnfoldedClean)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hv2 : Env.FrozenKillStepsV2 D Δ Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hres3 : ∀ (π' : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset → a ∉ Ω'.hidden.toFinset →
      (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') ∧ ¬ Ω'.VisiblePath π' ∧
      Ω'.OutsideCurFrame π' ∧ α₀ ∉ Ω'.hidden.toFinset ∧ a ∉ Ω'.hidden.toFinset ∧
      (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p := by
  rintro π' ℓ α₀ a τ_p_0 τ_p w' ⟨hr, hnv, hout, hα₀, hαh, ha⟩
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω := hbindings.hctx_eq hU
  have hrd : ∀ {v' : Value} {b : Binder}, Ω'.bindings[π'.pos]? = some (b, v') →
      Read v' π'.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := fun htgt => by
    cases hr with
    | base hl hrd =>
        simp only [Env.lookup, htgt, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact hrd
  rcases hbindings.keptFrom_or_residual hD hcl hdrop hr hnv with hk | hk | hk | hk
  · obtain ⟨b, v, v', hsrc, htgt, P, w, hrP, hnP, hwP, -, -⟩ := hk
    change w.toBC = w'.toBC at hwP
    have hnvis : ¬ Ω.VisiblePath ⟨π'.pos, P⟩ := by
      rintro ⟨x, u, hu, hvu⟩
      change Ω.bindings[π'.pos]? = _ at hu
      rw [hsrc] at hu
      cases hu
      rcases hnP with hn | hn
      · cases hn
      · exact hn hvu
    have hout₀ : Ω.OutsideCurFrame ⟨π'.pos, P⟩ := by
      unfold Env.OutsideCurFrame at hout ⊢
      rw [← hcur]
      exact hout
    have hα₀' : α₀ ∉ Ω.hidden.toFinset := by
      rwa [← hbindings.hidden_eq]
    have hαh' : a ∉ Ω.hidden.toFinset := by
      rwa [← hbindings.hidden_eq]
    have hk₀ := hv2.2 ⟨π'.pos, P⟩ ℓ α₀ a τ_p_0 τ_p w
      ⟨.base (by simp [Env.lookup, hsrc]) hrP, hnvis, hout₀, hα₀', hαh', ha⟩
    unfold HasType at hk₀ ⊢
    rw [hW, ← hwP]
    exact hk₀
  · obtain ⟨b, v', htgt, -, c, R, w, Α, inside, hf, hcl', hv, hrc, hw, -⟩ := hk
    change w.toBC = w'.toBC at hw
    have hsub : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some a)) ∅ w'.toBC τ_p :=
      hw ▸ Forgettable.visibleAlong_mutBorrow hf hcl' hv hrc
    unfold HasType
    rw [hW]
    exact hsub
  · obtain ⟨v', htgt, -, hf, hcl', hv⟩ := hk
    have hsub : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some a)) ∅ w'.toBC τ_p :=
      Forgettable.visibleAlong_mutBorrow hf hcl' hv (hrd htgt)
    unfold HasType
    rw [hW]
    exact hsub
  · exact hres3 π' ℓ α₀ a τ_p_0 τ_p w' hr hnv hout hα₀ hαh ha hk

/-- The part of `sim_inv` that a retargeting from a permissive source re-establishes without the
    pinned facts (`hidden_pinned`, `pinned_links`, `frozen_kill_steps`). -/
theorem RetargetedBindings.coreFacts_of_shrink (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hval : Env.AllValidLifetimes Γ Ω')
    (hhidden' : Env.HiddenWf Γ Ω')
    (hfrozen : Env.OuterFrozen Γ Ω') (hanch : Env.OuterAnchStoredP_m155I Γ Ω')
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.CoreSimInvariant D Δ Γ [] Ω' ∧ Env.ClosedCycles Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Env.HiddenWf Γ Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  have hwf' := hbindings.wellFormedAndLive hD hwf hval hU
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω := hbindings.hctx_eq hU
  refine ⟨⟨hwf', fun hm hb => by
      rw [Env.consAnonList_nil, hW]
      exact BindingRetargets.anonDroppable hpointwise hdrop hm hb, hfrozen, hanch⟩,
    RetargetedBindings.closedCycles hclosed hpointwise, ?_, hhidden'⟩
  intro ℓ n hcycle
  exact hbindings.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc hcycle

/-- A retargeting keeps the contained fold anchors: each binding is subtyped keeping them
    (`BindingRetargets`), from bindings with hidden fold anchors (`hidden_wf`); the hidden
    lifetimes only shrink and the anchor pairs are kept. -/
theorem RetargetedBindings.anchorsContained {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {Λ : Finset LoanId} (hbindings : RetargetedBindings D Δ Γ Ω Λ Ω.bindings Ω'.bindings)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hah : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsHidden) (hac : Env.AnchorsContained Γ Ω)
    (hu : Ω.upConstraints ⊆ Ω'.upConstraints := by simp) :
    Env.AnchorsContained Γ Ω' := by
  have hhid_eq : Ω'.hidden = Ω.hidden := BindingRetargets.hidden_flatMap hbindings.forall₂
  have key : ∀ {source target : List (Binder × Value)},
      List.Forall₂ (BindingRetargets D Δ Γ Ω) source target →
      (∀ p ∈ source, p.2.AnchorsHidden ∧ p.2.AnchorsContained (Env.hctx Γ Ω)) →
      ∀ p ∈ target, p.2.AnchorsContained (Env.hctx Γ Ω) := by
    intro source target h
    induction h with
    | nil => intro _ p hp; simp at hp
    | cons hhead _ ih =>
        intro hs p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · have h := hs _ (List.mem_cons_self ..)
          exact (hhead.2.2.2.2.2.2.2.2 h.1.anchorsDead).2 h.2
        · exact ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)) p hp
  intro b v hv
  exact (key hbindings.forall₂ (fun p hp => ⟨hah p.1 p.2 hp, hac p.1 p.2 hp⟩) (b, v) hv).ctxLe
    (Env.hctx_le_of_anchors hhid (fun p hp => by rw [hbindings.anchors_eq]; exact hp)
      (Env.hctx_up_of_sub hu (fun x hx => .inl (hhid_eq ▸ hx))
        (fun _ _ hl hnh => ⟨hl, fun h => hnh (hhid _ h)⟩)))

/-- **The G-7 discharge** (`reports/bc3-refute-r272.md` F6, `reports/bc3-refute-r273.md` L8):
    `RetargetedBindings.ForgetContextPinnedAnchored` (the open G-7 obligation of
    `RetargetedBindings.forgetContextKillSteps'`, `Reorg/Subtype.lean`) follows from
    `Env.PmbAnchorsHidden` on the source of the retargeting: its open case, a
    `Value.PinnedAnchoredAt` read in a target binding, is excluded
    (`Env.PmbAnchorsHidden.not_pinnedAnchoredAt_of_retarget`). -/
theorem RetargetedBindings.forgetContextPinnedAnchored_of_pmbAnchorsHidden {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hpmb : Env.PmbAnchorsHidden Γ Ω)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    RetargetedBindings.ForgetContextPinnedAnchored D Δ Γ Ω Ω' := by
  rintro pos b v' hget P' ℓ α₀ α τ_p_0 τ_p w' - - - ⟨Q, e, R, y, d, -, -, -, -, hpa⟩
  exact absurd hpa (hpmb.not_pinnedAnchoredAt_of_retarget (hbindings.hctx_eq hU) hbindings.forall₂ hget)

/-- **The G-7 discharge of `RetargetedBindings.ForgetContextKillSteps`**, shared by every consumer
    of `RetargetedBindings.residualKillStepsOn` (`reports/bc3-hcs-design-v17.md` R24.2):
    `RetargetedBindings.forgetContextKillSteps`, the contained fold anchors of the target
    (`RetargetedBindings.anchorsContained`), and its pinned anchored residue
    (`RetargetedBindings.ForgetContextPinnedAnchored`, `reports/bc3-assess-g7.md` §3.1(c)), from
    the conjunct `pmb_anchors_hidden` of the source. -/
theorem RetargetedBindings.forgetContextKillSteps' (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    RetargetedBindings.ForgetContextKillSteps D Δ Γ Ω Ω' := by
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhw : Env.HiddenWf Γ Ω := hconsΩ₀ ▸ hinv.hiddenWf
  refine RetargetedBindings.forgetContextKillSteps hD hbindings hinv
    (hbindings.anchorsContained (fun a ha => hbindings.hidden_eq ▸ ha) hhw.2.2.2
      (hconsΩ₀ ▸ hinv.anchorsContained) (by rw [hU])) ?_ hU
  exact hbindings.forgetContextPinnedAnchored_of_pmbAnchorsHidden (hconsΩ₀ ▸ hinv.pmbAnchorsHidden) hU

/-- A retargeting keeps `var_frozen`: each binding is subtyped, and subtyping keeps the
    variable payloads (`Call.subtype_varPayloads`). -/
theorem RetargetedBindings.varFrozen {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    {Λ : Finset LoanId} (hbindings : RetargetedBindings D Δ Γ Ω Λ Ω.bindings Ω'.bindings)
    (hvf : Env.VarPayloadsFrozen Γ' Ω) : Env.VarPayloadsFrozen Γ' Ω' := by
  have key : ∀ {source target : List (Binder × Value)},
      List.Forall₂ (BindingRetargets D Δ Γ Ω) source target →
      ∀ p' ∈ target, ∀ w ∈ Call.varPayloads p'.2, ∃ p ∈ source, w ∈ Call.varPayloads p.2 := by
    intro source target h
    induction h with
    | nil => intro p hp; simp at hp
    | cons hhead _ ih =>
        intro p' hp' w hw
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨_, List.mem_cons_self .., by
            rw [← Call.subtype_varPayloads hhead.2.2.1]; exact hw⟩
        · obtain ⟨p, hp, hm⟩ := ih p' hp' w hw
          exact ⟨p, List.mem_cons_of_mem _ hp, hm⟩
  exact hvf.transport subset_rfl (key hbindings.forall₂)

/-- **The simulation invariant up to policy P's pins across a retargeting, from a permissive
    source.** The lifetime-ending phase exits at the permissive mode
    (`Env.ReorgInvariant.finish`), so its closing `Reorg-Subtype` step — the drop of the hidden
    shared loans at `∅` — has no source `sim_inv`. Nothing in the re-establishment reads the
    source's mode. `hidden_pinned` up to the pending pins is stateless
    (`Env.HiddenPinnedPending.of_wf`), and `var_frozen` is transported from the source
    (`RetargetedBindings.varFrozen`). `frozen_kill_steps` (v2, hence v1) of the target is given,
    as the source has no `sim_inv` to transport it from. -/
theorem RetargetedBindings.simInvariantPending_of_permissiveV (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hhidden' : Env.HiddenWf Γ Ω')
    (hfrozen : Env.OuterFrozen Γ Ω') (hanch : Env.OuterAnchStoredP_m155I Γ Ω')
    (hpinned : Env.OuterPinned Γ Ω')
    (hpl : Env.PinnedLinks D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsV2 D Δ Γ Ω')
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hah : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsHidden)
    (hac : Env.AnchorsContained Γ Ω)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hvf : Env.VarPayloadsFrozen Γ Ω) (haa : Env.AnchorsAcyclic Ω)
    (hup' : Env.UpWf Γ Ω') (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimInvariantPending D Δ Γ Ω' := by
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := fun x hx => hhidden'.not_live x ((hhid x).mpr hx)
  have hval : Env.AllValidLifetimes Γ Ω' := by
    unfold Env.AllValidLifetimes
    intro p hp
    rw [Value.AllValidLifetimes.hctx_iff, hbindings.hidden_eq]
    exact Value.AllValidLifetimes.hctx_iff.mp
      (BindingRetargets.allValidLifetimes hbindings.forall₂ p hp)
  obtain ⟨hcore, hclosed', hacyc', hhidden''⟩ :=
    hbindings.coreFacts_of_shrink hD hwf hdrop hclosed hacyc hval hhidden' hfrozen hanch hU
  exact ⟨hcore, hclosed', hacyc', hhidden'',
    Env.HiddenPinnedPending.of_wf hcore.wellFormedAndLive hhidden'' hup' hpinned,
    hbindings.pinnedLinks hD hwf hpl hU, hfks.v1, horc,
    hbindings.anchorsContained (fun a ha => (hhid a).mp ha) hah hac (by rw [hU]), by simpa [Env.consAnonList] using hbindings.varFrozen hvf,
    Env.AnchorsAcyclicW.ofReal (haa.of_anchors_eq hbindings.anchors_eq),
    Env.FrozenKillSteps2W.ofReal ⟨hfks, fun _ _ _ _ _ _ _ _ _ _ hi => by
      rcases hi with hi | ⟨-, hi⟩
      · exact absurd hi Env.not_insideFoldedNotHidingHeld_zero
      · exact absurd hi Env.not_revealablePathHeld_zero⟩, hup'⟩

/-- `RetargetedBindings.simInvariantPending_of_permissiveV` (kept name for its callers). -/
theorem RetargetedBindings.simInvariantPending_of_permissiveV2 (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hhidden' : Env.HiddenWf Γ Ω')
    (hfrozen : Env.OuterFrozen Γ Ω') (hanch : Env.OuterAnchStoredP_m155I Γ Ω')
    (hpinned : Env.OuterPinned Γ Ω')
    (hpl : Env.PinnedLinks D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsV2 D Δ Γ Ω')
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hah : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsHidden)
    (hac : Env.AnchorsContained Γ Ω)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hvf : Env.VarPayloadsFrozen Γ Ω) (haa : Env.AnchorsAcyclic Ω)
    (hup' : Env.UpWf Γ Ω') (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimInvariantPending D Δ Γ Ω' :=
  hbindings.simInvariantPending_of_permissiveV hD hwf hdrop hclosed hacyc hhid hhidden' hfrozen
    hanch hpinned hpl hfks horc hah hac hvf haa hup' hU

/-- **`sim_inv` without the P3D and outer kill-step fields across a retargeting** (F6″ D6,
    `reports/bc3-design-f6b.md` §9.1): no bridge. `RetargetedBindings.simInvariant` adds the two kits. -/
theorem RetargetedBindings.simInvariantNoP3 (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hout : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hview : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
      ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hres : BindingsResKept Ω.bindings Ω'.bindings)
    (houterK : Env.OuterBindingsKept Ω Ω')
    (hff : BindingsFoldFieldsKept Ω.bindings Ω'.bindings)
    (hvk : BindingsViewKept (Env.hctx Γ Ω) Ω.bindings Ω'.bindings)
    (hexp : (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) →
      ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') → Ω'.VisiblePath π' →
      ¬ Ω'.OutsideCurFrame π' → Env.ExposedBorrow Ω ℓ α₀ → α₀ ∈ Ω'.hidden →
        α₀ ∈ Env.prot Γ Ω')
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hup' : Env.UpWf Γ Ω') (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimInvariantNoP3 D Δ Γ [] Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf := (hconsΩ₀ ▸ hinv.core.wellFormedAndLive).mono_allowDead
  have hhw : Env.HiddenWf Γ Ω := hconsΩ₀ ▸ hinv.hiddenWf
  obtain ⟨hhid, hval, hhidden'⟩ := hbindings.hiddenWf_selfref hhw
  have hhidden' := hhidden' hview
  have hwf' := hbindings.wellFormedAndLive hD hwf hval hU
  have hconsΩ'₀ : Env.consAnonList [] Ω' = Ω' := by simp [Env.consAnonList]
  have hpl := hbindings.pinnedLinks hD hwf (hconsΩ₀ ▸ hinv.pinnedLinks) hU
  obtain ⟨hfrozen, houter⟩ :=
    hinv.outerFacts hhid (fun p hp => by rw [hbindings.anchors_eq]; exact hp) hout
  have hhp : Ω'.HiddenPinned Γ := Env.HiddenPinned.of_exposed (hconsΩ₀ ▸ hinv.hiddenPinned) hhid
    (Env.prot_congr_perm (Ω := Ω) (Ω' := Ω') rfl fun p => by rw [hbindings.anchors_eq]).subset
    hwf' hhidden' hup' houter (hexp hhid)
  have hrk := hbindings.residualKillStepsOn (Finset.range Ω.curFrame.bindings.length) hinv hcur
    (fun i hi => hbindings.getElem?_of_outerBindingsKept houterK
      (Nat.le_of_not_lt fun h => hi (Finset.mem_range.mpr h)))
    (fun _ _ _ _ hq hq' => ⟨hff.get hq hq', hres.get hq hq'⟩)
    (.of_curFrame hcur fun _ hi => Finset.mem_range.mp hi)
    (RetargetedBindings.forgetContextKillSteps' hD hbindings hinv hU) hU
  have hfks := hbindings.frozenKillSteps_of_residual hD
    (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
    (hconsΩ₀ ▸ hinv.core.anonDroppable) (hconsΩ₀ ▸ hinv.frozenKillSteps.1) hhid hcur
    (fun π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hprem hex hk =>
      (hrk π' ℓ α₀ α τ_p_0 τ_p w' hr hnv hk).1 hprem hex) hU
  have hp2 : Env.HiddenPinned2 Γ Ω' := hbindings.hiddenPinned2_res hinv hres
  have hv2src : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real
    simpa only [Env.consAnonList_nil] using h.1
  have hO := hbindings.outerView_of_residual hD
    (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
    (hconsΩ₀ ▸ hinv.core.anonDroppable) hv2src hcur
    (fun π' ℓ α₀ a τ_p_0 τ_p w' hr hnv ho hh hαh hfr hk =>
      (hrk π' ℓ α₀ (some a) τ_p_0 τ_p w' hr hnv hk).2 a rfl ho hh hαh hfr) hU
  have hheld : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' :=
    .of_v1_zero hfks (hp2.revealLive hwf'.consHidesNothing) hO
  have hdrop' : Env.AnonDroppable D Δ (Env.hctx Γ Ω') Ω' := fun hm hb => by
    rw [hbindings.hctx_eq hU]
    exact BindingRetargets.anonDroppable hpointwise hinv.core.anonDroppable hm hb
  have hk : Env.SimKitB D Δ Γ Ω' :=
    Env.SimKitB.of_retarget (hinv.kitB : Env.SimKitB D Δ Γ Ω) (hbindings.hctx_eq hU) hpointwise
  /- `dead_forms_outer`: the outer frames' bindings are kept (`houterK`), so are the hidden
     lifetimes, anchor pairs and hidden extension (`Env.DeadFormsOuter.of_outerBindings_w2`);
     `pinned_dead_forms` follows from the target's `frozen_kill_steps`. -/
  have hdo : Env.DeadFormsOuter D Δ Γ (Env.consAnonList [] Ω') := by
    rw [hconsΩ'₀]
    exact Env.DeadFormsOuter.of_outerBindings_w2 (hconsΩ₀ ▸ hinv.deadFormsOuter) hcur
      (fun j hj => hbindings.getElem?_of_outerBindingsKept houterK hj)
      (fun a => by rw [hbindings.hidden_eq]) (fun p => by rw [hbindings.anchors_eq])
      (hbindings.hctx_eq hU)
  refine Env.SimInvariant.PreFlip.toNoP3O (hvf := by
    simpa [Env.consAnonList] using
      hbindings.varFrozen (by simpa [Env.consAnonList] using hinv.varFrozen)) (hk := hk)
    (hdo := .of_deadFormsOuter hdo)
    (hpin2V := by
      simpa only [Env.consAnonList_nil] using
        hbindings.curHiddenPinned2V_res hinv hcur hres hvk hview) ?_
  refine ⟨⟨hwf', hdrop', hfrozen,
    hbindings.outerAnch_m151D houterK hcur (hconsΩ₀ ▸ hinv.core.outerAnch) hU⟩, ?_,
    hbindings.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed
      hinv.borrowDepAcyclic, hconsΩ'₀ ▸ hhidden', hconsΩ'₀ ▸ hhp, hconsΩ'₀ ▸ hpl,
    by rw [hconsΩ'₀]; exact Env.frozenKillStepsHeld_zero.mpr hfks, by rw [hconsΩ'₀]; exact horc,
    by rw [hconsΩ'₀]; exact hbindings.anchorsContained hhid hhw.2.2.2 (hconsΩ₀ ▸ hinv.anchorsContained) (by rw [hU]),
    Env.HiddenPinned2W.ofReal (hconsΩ'₀ ▸ hp2),
    by rw [hconsΩ'₀]; exact (hconsΩ₀ ▸ hinv.anchorsAcyclic).of_anchors_eq hbindings.anchors_eq,
    by simpa only [Env.consAnonList_nil, List.length_nil] using Env.FrozenKillSteps2W.ofReal hheld,
    by rw [hconsΩ'₀]; exact hup'⟩
  have hconsΩ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hconsΩ' : Env.consAnonList [] Ω' = Ω' := by simp [Env.consAnonList]
  have hclosed : Env.ClosedCycles Ω := hconsΩ ▸ hinv.closedCycles
  rw [hconsΩ']
  exact RetargetedBindings.closedCycles hclosed hpointwise

/-- The bindings of a retargeting are the source's or their `Subtype` retargets, position by
    position (round m16). -/
theorem RetargetedBindings.subtypeRel_m16 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} :
    ∀ {Λ : Finset LoanId} {l l' : List (Binder × Value)},
      RetargetedBindings D Δ Γ Ω Λ l l' → l'.length = l.length ∧
        ∀ j : Nat, l'[j]? = l[j]? ∨ ∃ (b : Binder) (v v' : Value) (Λ' : Finset LoanId),
          l[j]? = some (b, v) ∧ l'[j]? = some (b, v') ∧ Subtype D Δ (Env.hctx Γ Ω) ∅ Λ' v v'
  | _, _, _, .nil => ⟨rfl, fun _ => .inl rfl⟩
  | Λ, s :: ss, t :: ts, .cons hbr hs htl => by
      obtain ⟨hlen, hrel⟩ := RetargetedBindings.subtypeRel_m16 htl
      refine ⟨by simp [hlen], fun j => ?_⟩
      cases j with
      | zero =>
          refine .inr ⟨s.1, s.2, t.2, Λ, rfl, ?_, hs⟩
          simp only [List.getElem?_cons_zero, Option.some.injEq]
          rw [hbr.1]
      | succ j => simpa using hrel j

/- Round m227A: `RetargetedBindings.simKits_m16` (the landing and promise kits across a
   retargeting, by the deleted row `Env.SimKitOpen.subtypeRetarget`) is deleted; its readers take
   the two clauses as explicit arguments. -/

/- Round m223A: `RetargetedBindings.simKitKS_m16` (the kill-step kit by the row
   `Env.SimKitOpen.subtypeRetargetKS`) is deleted with the row: its readers supply the kit
   (`RetargetedBindings.simKitKS_of_layout_m221I`, `Env.SimKitKS.of_keptOne_m197A`). -/

/-- **F‴ₕ across a retargeting keeping the unreserved loans** (m221I, ported m223A): the proof of
    `RetargetedBindings.residualKillStepsOnFH` (hidden-unprotected branch) without the final
    weakening "view ⟹ `α₀`": a kept target borrow has the source's F‴ₕ form (`Subtype.mbOrigin`,
    first origin: same signature); a re-derived one sits at a weakly pinnable source position,
    impossible for a hidden unprotected `α₀` (L7.2 of the source) unless inside a reserved loan
    made inactive, a forget context; in a forget context of the target the local well-formedness
    gives the kill-step at the view (`RetargetedBindings.ForgetContextKillSteps`); inside a fold
    hiding the chain the borrow is exempt. -/
theorem RetargetedBindings.fksViewHidUnprot_m221I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hres : BindingsResKept Ω.bindings Ω'.bindings)
    (hfc : RetargetedBindings.ForgetContextKillSteps D Δ Γ Ω Ω')
    (hvk : BindingsViewKept (Env.hctx Γ Ω) Ω.bindings Ω'.bindings)
    (hview : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings → ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  intro π' ℓ α₀ a τ_p_0 τ_p w' hr hnv hne hnp
  have hconsΩ₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hconsΩ₀ ▸ hinv.hiddenWf
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω := hbindings.hctx_eq hU
  have hA : Ω'.anchors = Ω.anchors := hbindings.anchors_eq
  obtain ⟨pos, P'⟩ := π'
  obtain ⟨b, v', htgt, hrd⟩ : ∃ b v', Ω'.bindings[pos]? = some (b, v') ∧
      Read v' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
    cases hr with
    | base hl hrd =>
        obtain ⟨⟨b, v'⟩, htgt, hv⟩ := Option.map_eq_some_iff.mp hl
        simp only at hv
        subst hv
        exact ⟨b, v', htgt, hrd⟩
  obtain ⟨⟨b₀, v⟩, hsrc, hb, -, hsub, -, hwf', -⟩ :=
    BindingRetargets.getElem?_target hbindings.forall₂ htgt
  simp only at hb
  subst hb
  have hp2₀ : Ω.HiddenPinned2 Γ := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenPinned2.real
  have hPeq : Env.prot Γ Ω = Env.prot Γ Ω' :=
    Env.prot_congr_perm rfl fun p => by rw [hbindings.anchors_eq]
  have hsubj : α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' ∨
      ∃ a', (some a : Option Lifetime) = some a' ∧ a' ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' := by
    rcases hnp with ⟨hh, h1, -⟩ | ⟨h1, h2, -⟩
    · exact .inl (Finset.mem_sdiff.mpr ⟨hh, h1⟩)
    · exact .inr ⟨a, rfl, Finset.mem_sdiff.mpr ⟨h1, h2⟩⟩
  have hvl : v.VmlLive (Env.hctx Γ Ω) :=
    VmlLive.of_allValidLifetimes (hwal.allLive _ (List.mem_of_getElem? hsrc))
  /- origins 2 (inside a reserved loan made inactive) and 3: a forgettable context of the target -/
  have hforget : (b₀ = .anon ∨ v'.ForgetBlockedAlong P' ∨
      ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (u : Value) (r : LoanId),
        P' = Q ++ e :: R ∧ Read v' Q u ∧ u.resLoanFlag = some (r, false)) →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p := by
    intro hctx
    rw [hW]
    exact hfc pos b₀ v' htgt P' ℓ α₀ (some a) τ_p_0 τ_p w' hrd hsubj hctx
  /- origin 1 (when source is non-visible): the borrow is kept with its signature -/
  have hkeptNonVis : ∀ (P : PathElems) (w : Value),
      Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (b₀ = .anon ∨ ¬ v.VisibleAlong P) →
      w.toBC = w'.toBC → (∀ b, v.InsideFoldedHidingAlong P b → v'.InsideFoldedHidingAlong P' b) →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p := by
    intro P w hrP hvis hwP hH
    have hread : EnvRead Ω ⟨pos, P⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
      .base (by simp [Env.lookup, hsrc]) hrP
    have hnvis : ¬ Ω.VisiblePath ⟨pos, P⟩ := by
      rintro ⟨x, u, hu, hvu⟩
      change Ω.bindings[pos]? = _ at hu
      rw [hsrc] at hu
      cases hu
      rcases hvis with hn | hn
      · cases hn
      · exact hn hvu
    have hT : ∀ β, Ω.InsideFoldedHiding ⟨pos, P⟩ β → Ω'.InsideFoldedHiding ⟨pos, P'⟩ β := by
      intro β hi
      obtain ⟨b₁, u, hu, hiu⟩ := Env.insideFoldedHiding_iff_along.mp hi
      change Ω.bindings[pos]? = _ at hu
      rw [hsrc] at hu
      cases hu
      exact Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hH β hiu⟩
    have hexBack : ∀ {y : Lifetime}, ¬ Ω'.InsideFoldedHidingChain ⟨pos, P'⟩ y →
        ¬ Ω.InsideFoldedHidingChain ⟨pos, P⟩ y := by
      intro y hex hi
      refine hex ?_
      rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hη, hi⟩
      · exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inl (hT y hi))
      · have hi' := hT η hi
        have hηh : η ∈ Ω'.hidden := by
          obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, -, -, hr, hm⟩ := hi'
          exact EnvRead.hidden_subset hr η (by simp [Value.hidden, hm])
        exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inr ⟨η,
          Env.chain_of_hidden (fun p hp => by rw [hA]; exact hp)
            (fun z₁ z₂ h _ => Env.mem_hidden_of_mem_anchors (by rw [hA]; exact h)) hη hηh, hi'⟩)
    have hnpΩ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨pos, P⟩ α₀) ∨
        (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨pos, P⟩ a) :=
      hnp.imp
        (fun ⟨hh, hnp', hex⟩ => ⟨by rw [← hbindings.hidden_eq]; exact hh, by rwa [hPeq],
          hexBack hex⟩)
        (fun ⟨hh, hnp', hex⟩ => ⟨by rw [← hbindings.hidden_eq]; exact hh, by rwa [hPeq],
          hexBack hex⟩)
    have hk := hfv ⟨pos, P⟩ ℓ α₀ a τ_p_0 τ_p w hread hnvis hne hnpΩ
    rw [hW]
    unfold HasType at hk ⊢
    rwa [hwP] at hk
  rcases hnp with ⟨hh, hnpα, hex⟩ | ⟨hah, hnpa, hex⟩
  · have hα₀ : α₀ ∈ Ω.hidden := by
      rw [← hbindings.hidden_eq]
      exact List.mem_toFinset.mp hh
    have hsrcPin : ∀ (x : String) (P : PathElems) (α₁ : Option Lifetime) (τ₁ : BC.Ty)
        (w : Value), Ω.bindings[pos]? = some (.named x, v) →
        Read v P (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w) →
        v.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P → False := fun x P α₁ τ₁ w hx hrP hpP =>
      hnpα (hPeq ▸ hp2₀ ⟨pos, P⟩ ℓ α₀ α₁ τ_p_0 τ₁ w
        (.base (by simp [Env.lookup, hx]) hrP) ⟨x, v, hx, hpP⟩ hα₀)
    have hkeptAt : ∀ (P : PathElems) (w : Value),
        Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        w.toBC = w'.toBC → (∀ b, v.InsideFoldedHidingAlong P b → v'.InsideFoldedHidingAlong P' b) →
        HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p := by
      intro P w hrP hwP hH
      by_cases hvis : b₀ = .anon ∨ ¬ v.VisibleAlong P
      · exact hkeptNonVis P w hrP hvis hwP hH
      · simp only [not_or, not_not] at hvis
        obtain ⟨hnamed, hva⟩ := hvis
        cases b₀ with
        | anon => exact absurd rfl hnamed
        | named x =>
            exact (hsrcPin x P (some a) τ_p w hsrc hrP (hva.pinnableAlong
              (UnfoldedClean.of_wellFormed hD (hwal.mono_allowDead.bindingsWf _
                (List.mem_of_getElem? hsrc))))).elim
    have hc : Ω.chain α₀ = Ω'.chain α₀ :=
      Env.chain_congr hbindings.hidden_eq.symm hbindings.anchors_eq.symm α₀
    rcases hsub.mbOrigin (fun η => η = α₀ ∨ η ∈ Ω'.chain α₀) hvl P'
        ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ w' hrd rfl with
      ⟨P, w, hrP, hwP, hH, -, -⟩ | ⟨P, α₁, τ₁, w, hrP, hpP, hrl⟩ | hfb | ⟨a', ha, hh'⟩
    · exact hkeptAt P w hrP hwP hH
    · cases b₀ with
      | anon => exact hforget (.inl rfl)
      | named x =>
          by_cases hRL : ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u : Value)
              (r : LoanId), P = P₁ ++ e :: P₂ ∧ Read v P₁ u ∧ u.resLoanFlag = some (r, false)
          · obtain ⟨P₁, e, P₂, u, r, hP, hu, hf⟩ := hRL
            have hid : u.resLoanId = some r := by
              cases u with
              | resLoan res =>
                  simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hf
                  simp [Value.resLoanId, hf.1]
              | _ => simp [Value.resLoanFlag] at hf
            obtain ⟨Q₁, e', Q₂, u', hQ, hu', hr'⟩ := hrl r ⟨P₁, e, P₂, u, hP, hu, hid⟩
            obtain ⟨res', hf'⟩ := Value.resLoanFlag_of_resLoanId hr'
            cases res' with
            | false => exact hforget (.inr (.inr ⟨Q₁, e', Q₂, u', r, hQ, hu', hf'⟩))
            | true =>
                exact (hbindings.keep_of_resKept hinv hres pos _ v v' hsrc htgt r P₁ Q₁ u u'
                  hu hf hu' hf').elim
          · refine (hsrcPin x P α₁ τ₁ w hsrc hrP fun P₁ e P₂ u hP hu hblk => ?_).elim
            rw [hc] at hblk
            by_cases hid : u.resLoanId = none
            · exact hpP P₁ e P₂ u hP hu ⟨hblk, hid⟩
            · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
              exact hRL ⟨P₁, e, P₂, u, r, hP, hu, Value.resLoanFlag_of_pinBlocks hr hblk⟩
    · exact hforget (.inr (.inl hfb))
    · refine absurd (Env.InsideFoldedHidingChain.iff_exists.mpr ?_) hex
      rcases ha with rfl | hη
      · exact .inl (Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hh'⟩)
      · exact .inr ⟨a', hη, Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hh'⟩⟩
  · have haΩ : a ∈ Ω.hidden := by
      rw [← hbindings.hidden_eq]
      exact List.mem_toFinset.mp hah
    rcases hvk.get hsrc htgt hvl P' ℓ α₀ a τ_p_0 τ_p w' hrd with
      ⟨P, w, hrP, hwP, hH, -, -, -⟩ | hfb | hrf | ho
    · by_cases hvis : b₀ = .anon ∨ ¬ v.VisibleAlong P
      · exact hkeptNonVis P w hrP hvis hwP hH
      · simp only [not_or, not_not] at hvis
        obtain ⟨hnamed, hva⟩ := hvis
        cases b₀ with
        | anon => exact absurd rfl hnamed
        | named x =>
            exfalso
            have ha_mem : a ∈ v.toBC.lifetimes :=
              Read.toBC_lifetimes_subset hrP hva
                (by simp [Value.toBC, BC.Ty.lifetimes])
            have hdis := hhw.2.2.1 x v (List.mem_of_getElem? hsrc)
            have hin : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
              Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr haΩ, ha_mem⟩
            rw [hdis] at hin
            exact Finset.notMem_empty a hin
    · exact hforget (.inr (.inl hfb))
    · exact hforget (.inr (.inr hrf))
    · cases b₀ with
      | anon => exact hforget (.inl rfl)
      | named x =>
          exact absurd haΩ (hview x v' (List.mem_of_getElem? htgt) a
            (Value.InOpenBC.mem_toBC hrd ho))

/-- F‴ₕ across a retargeting from a `sim_inv` source keeping the unreserved loans: no row
    `Env.SimKitOpen.fksVA` (m221I, ported m223A). -/
theorem RetargetedBindings.fksViewHidUnprot_of_sim_m221I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hres : BindingsResKept Ω.bindings Ω'.bindings)
    (hvk : BindingsViewKept (Env.hctx Γ Ω) Ω.bindings Ω'.bindings)
    (hview : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings → ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' :=
  hbindings.fksViewHidUnprot_m221I hinv.toNoP3
    (by simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot) hres
    (hbindings.forgetContextKillSteps' hinv.core.wellFormedAndLive.declsWf hinv.toNoP3 hU)
    hvk hview hU

private theorem RetargetedBindings.simInvariant (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hout : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings)
    (hview : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
      ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hres : BindingsResKept Ω.bindings Ω'.bindings)
    (houterK : Env.OuterBindingsKept Ω Ω')
    (hff : BindingsFoldFieldsKept Ω.bindings Ω'.bindings)
    (hvk : BindingsViewKept (Env.hctx Γ Ω) Ω.bindings Ω'.bindings)
    (hexp : (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) →
      ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') → Ω'.VisiblePath π' →
      ¬ Ω'.OutsideCurFrame π' → Env.ExposedBorrow Ω ℓ α₀ → α₀ ∈ Ω'.hidden →
        α₀ ∈ Env.prot Γ Ω')
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hup' : Env.UpWf Γ Ω') (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimInvariant D Δ Γ [] Ω' :=
  have h := RetargetedBindings.simInvariantNoP3 hD hinv.toNoP3 hout hbindings hview hcur hres
    houterK hff hvk hexp horc hup' hU
  /- the outer bindings are kept (`houterK`): the stored landing clauses and the kill-step kit
     are the source's (no row `Env.SimKitOpen.subtypeRetarget` / `subtypeRetargetKS`, round
     m197A) -/
  have hkeep : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun _ hj => hbindings.getElem?_of_outerBindingsKept houterK hj
  have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [hbindings.hidden_eq]
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hbindings.anchors_eq]
  have hland := hinv.outerSame_m197A hcur hkeep hH hA
  /- F‴ₕ: no row `Env.SimKitOpen.fksVA` (round m223A, `fksViewHidUnprot_of_sim_m221I`) -/
  h.toSimO_m98I hland.1 hland.2 (Env.SimKitKS.of_outerSame hinv hcur hkeep hH hA hU)
    (hfva := by simpa only [Env.consAnonList_nil] using
      hbindings.fksViewHidUnprot_of_sim_m221I hinv hres hvk hview hU)
    /- round m248B: `outer_unexposed` (the outer bindings are kept) -/
    (hou := by
      simpa only [Env.consAnonList_nil] using
        (show Env.MembersUnexposed_m210C D Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerUnexposed).of_outerSub_m248B
          (fun j hj => ⟨hcur ▸ hj, hkeep j (hcur ▸ hj)⟩)
          (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA))
    /- round m354A: `outer_nf_syn` (the outer bindings are kept) -/
    (hnf := hinv.outerNFSyn_outerSame_m354A hcur hkeep hH hA)
    (hmb := hinv.outerMbSyn_outerSame_m367B hcur hkeep hH hA)
    /- round m418B: `rb_hidden_eq` (the retargeting keeps every reserved borrow's initial
       lifetimes, `BindingRetargets.reservedRecordsRel`, and the hidden lifetimes) -/
    (hrb := by
      rw [Env.consAnonList_nil]
      exact hinv.rbNil_m418B.ofReservedRel (BindingRetargets.reservedRecordsRel hbindings.forall₂)
        fun a ha => (hH a).mp ha)

/-- A retargeting keeps the hidden lifetimes; one of the current frame keeps
    `outer_revealed_covered`. -/
theorem RetargetedBindings.outerRevealedCovered_withCurFrame {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {out : List (Binder × Value)} (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings (Ω.withCurFrame out).bindings) (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.OuterRevealedCovered D Δ Γ (Ω.withCurFrame out) := by
  have heq : (Ω.withCurFrame out).hidden = Ω.hidden := hbindings.hidden_eq
  exact Env.OuterRevealedCovered.of_outFrames_hctx (Ω := Ω) hinv.outerRevealedCovered
    (fun p hp => by rwa [Env.outFrames_bindings_withCurFrame] at hp) (fun a => by rw [heq])
    hbindings.hctx_eq

private theorem upWf_withCurFrame {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {out : List (Binder × Value)}
    (hup : Env.UpWf Γ Ω)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.withCurFrame out).bindings)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ (Ω.withCurFrame out).toBC.bindings → β ∉ τ.lifetimes) :
    Env.UpWf Γ (Ω.withCurFrame out) := by
  have hhid : (Ω.withCurFrame out).hidden = Ω.hidden := hbindings.hidden_eq
  have hanc : (Ω.withCurFrame out).anchors = Ω.anchors := hbindings.anchors_eq
  refine ⟨fun c hc => ?_, fun c hc β hle x v hmem => ?_, fun β hβ c hc hreach => ?_⟩
  · simpa only [Env.upConstraints_withCurFrame, hhid] using hup.1 c hc
  · rw [Env.bindings_eq_curFrame_append, List.mem_append] at hmem
    rcases hmem with hcur | hout
    · refine hup_r' c hc β hle x v.toBC ?_
      simp only [Env.toBC, bindingsToBC, List.mem_filterMap]
      exact ⟨(BC.Binder.named x, v), hcur, rfl⟩
    · rw [← Env.outFrames_bindings, Env.outFrames_bindings_withCurFrame] at hout
      exact hup.2.1 c hc β hle x v (Env.mem_bindings_of_mem_outFrames hout)
  · have hreach' : c.shorter ∈ Ω.reach {β} :=
      Env.reach_mono_of_anchors (Finset.Subset.refl _) (fun p hp => by rwa [← hanc]) hreach
    exact hup.2.2 β hβ c hc hreach'

/-- Checked retargeting, retaining the actual subtype step and its binding
    witness for clients that also transport counted dependencies. -/
theorem Env.exists_retargeted_subtype {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.ValidLifetimes Γ Ω_r')
    (hD : D.WellFormed)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ω_r'.bindings → β ∉ τ.lifetimes) :
    ∃ Ω' : Env,
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      EnvSubtype D Δ Γ Ω Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨out, hbindings, hframes, hto, hfrozen, hview, hcur, hres, houter, hff, hvk⟩ :=
    Env.exists_retargeted_withCurFrame hinv hsub hall hD
  have hup' := upWf_withCurFrame (by simpa only [Env.consAnonList_nil] using hinv.upWf)
    hbindings (by rwa [hto])
  exact ⟨Ω.withCurFrame out, hbindings, hbindings.envSubtype hframes,
    hbindings.simInvariant hD hinv hfrozen hview hcur hres houter hff hvk (fun _ _ _ _ _ _ _ hr hvis _ _ ha =>
      hbindings.exposed_prot_res hinv hres hr hvis ha)
      (hbindings.outerRevealedCovered_withCurFrame hinv) hup', hto⟩

/-- `Env.exists_retargeted_subtype` from a source whose pins are done (`Env.HiddenDeadPinned`)
    and whose live borrows at no position `low` admits: `hidden_pinned` of the target is open
    only at the borrows `Env.ExposedUnpinned`. -/
theorem Env.exists_retargeted_subtype_pinned {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {pins : Value → PathElems → Prop}
    (_hpin : Ω.HiddenDeadPinned Γ pins) {low : Path → Prop} (_hlow : ∀ ρ, ¬ low ρ)
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.ValidLifetimes Γ Ω_r')
    (hD : D.WellFormed)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ω_r'.bindings → β ∉ τ.lifetimes) :
    ∃ Ω' : Env,
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      EnvSubtype D Δ Γ Ω Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨out, hbindings, hframes, hto, hfrozen, hview, hcur, hres, houter, hff, hvk⟩ :=
    Env.exists_retargeted_withCurFrame hinv hsub hall hD
  have hup' := upWf_withCurFrame (by simpa only [Env.consAnonList_nil] using hinv.upWf)
    hbindings (by rwa [hto])
  refine ⟨Ω.withCurFrame out, hbindings, hbindings.envSubtype hframes,
    hbindings.simInvariant hD hinv hfrozen hview hcur hres houter hff hvk
      (fun _ _ _ _ _ _ _ hr hvis _ _ ha => hbindings.exposed_prot_res hinv hres hr hvis ha)
      (hbindings.outerRevealedCovered_withCurFrame hinv) hup', hto⟩

/-- The checked construction changes only the current frame's bindings,
    retaining the exact original tail, not merely its frame-marker shape. -/
theorem Env.exists_retargeted_subtype_withCurFrame {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.ValidLifetimes Γ Ω_r')
    (hD : D.WellFormed)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ω_r'.bindings → β ∉ τ.lifetimes) :
    ∃ out : List (Binder × Value),
      RetargetedBindings D Δ Γ Ω Ω.loanSet
        Ω.bindings (Ω.withCurFrame out).bindings ∧
      EnvSubtype D Δ Γ Ω (Ω.withCurFrame out) ∧
      Env.SimInvariant D Δ Γ [] (Ω.withCurFrame out) ∧
      (Ω.withCurFrame out).toBC = Ω_r' := by
  obtain ⟨out, hr, hf, ht, ho, hv, hc, hres, houter, hff, hvk⟩ :=
    Env.exists_retargeted_withCurFrame hinv hsub hall hD
  have hup' := upWf_withCurFrame (by simpa only [Env.consAnonList_nil] using hinv.upWf)
    hr (by rwa [ht])
  exact ⟨out, hr, hr.envSubtype hf, hr.simInvariant hD hinv ho hv hc hres houter hff hvk
    (fun _ _ _ _ _ _ _ hr' hvis _ _ ha => hr.exposed_prot_res hinv hres hr' hvis ha)
    (hr.outerRevealedCovered_withCurFrame hinv) hup', ht⟩

end BorrowCheck.LLBCA

end
