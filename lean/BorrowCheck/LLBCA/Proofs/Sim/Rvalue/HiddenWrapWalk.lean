module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrapEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenMove
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AlphaAtWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SameShapeWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsInvariant

/-! # The hidden-loan wrap and the anchor walks

Writing `SL false ℓ β cur` in place of the value `cur` stored at a path inserts a single
hidden `.loan` edge. An `OuterSharedLoans` walk crosses it with `enterSharedLoan`, which
leaves the accumulated set unchanged (the loan is hidden), so every walk of the source
environment is matched by a walk of the result reaching the corresponding path with the
same set. Hence `cyclic_sets_covered` survives the wrap (Rv-SharedBorrow-Borrow /
Rv-SharedBorrow-Loan), and so does `hidden_wf`: the ADT values keep their headers and hidden
lists at related paths, the hidden lifetimes and the BC views are unchanged. -/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A shared borrow is a leaf: every read of it is itself. -/
theorem Read.shrBorrow_inv {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value} {P : PathElems} {r : Value}
    (hr : Read (.shrBorrow ℓ α₀ τ₀ α τ) P r) : r = .shrBorrow ℓ α₀ τ₀ α τ := by
  cases P with
  | nil => exact (hr.det (.base rfl rfl))
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      simp [Value.childAt] at hc

/-- A step `e` taken right after a prefix `P₁` of the relocation `R` of a path `P` through the
    wrap at `S` is taken right after the origin `Q₁` of `P₁` in `P`: the inserted `loan` edge
    is never the step itself. -/
theorem NestedPath.step_back {S P R Q₁ P₁ P₂ : PathElems} {e : PathElem}
    (hR : NestedPath S P R) (h₁ : NestedPath S Q₁ P₁) (hRe : R = P₁ ++ e :: P₂) :
    ∃ P₂', P = Q₁ ++ e :: P₂' := by
  cases hR with
  | outside hns hRP =>
      subst hRP
      cases h₁ with
      | outside _ hP₁ =>
          subst hP₁
          exact ⟨P₂, hRe⟩
      | @inside Y hQ₁ hP₁ =>
          subst hQ₁ hP₁
          exact (hns ⟨PathElem.loan :: Y ++ e :: P₂, by rw [hRe]; simp⟩).elim
  | @inside X hP hRX =>
      subst hP hRX
      cases h₁ with
      | outside hns₁ hP₁ =>
          subst hP₁
          rcases List.append_eq_append_iff.mp hRe with ⟨a', hQ, -⟩ | ⟨c', hS, hc'⟩
          case inl => exact (hns₁ ⟨a', hQ.symm⟩).elim
          case inr =>
            cases c' with
            | nil => exact (hns₁ ⟨[], by simpa using hS⟩).elim
            | cons d c'' =>
                simp only [List.cons_append, List.cons.injEq] at hc'
                obtain ⟨rfl, -⟩ := hc'
                exact ⟨c'' ++ X, by rw [hS]; simp⟩
      | @inside Y hQ₁ hP₁ =>
          subst hQ₁ hP₁
          simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
            List.cons.injEq, true_and] at hRe
          exact ⟨P₂, by rw [hRe]; simp⟩

section HwOuterWalk

variable {Ω : Env} {i : Nat} {P : PathElems} {root cur out : Value} {ℓ' : LoanId}
  {βw : Option Lifetime} {vw : Bool}

/-- The `OuterSharedLoans` analogue of `HwCorr.fwd_elim`: at the cut the walk of the result
    first crosses the inserted hidden loan, with an unchanged set. -/
theorem HwCorr.fwd_elim_outer {Γ : LftCtx} {Ω₁ : Env} {π π_e ρ : Path} {v v₁ : Value}
    {Ps : Projs} {Α Α' B : BC.LftSet} (hAB : Α ⊆ B)
    (hc : HwCorr i P cur (.shrLoan vw ℓ' βw cur) π v ρ v₁)
    (hsame : ∀ {ρ : Path} {B₀ : BC.LftSet}, Α ⊆ B₀ → Env.NestedPath i P π ρ →
      Env.NotAboveCut i P π →
      ∃ B' ρ_e, Env.NestedPath i P π_e ρ_e ∧ OuterSharedLoans Γ Ω₁ B₀ ρ v Ps B' ρ_e ∧
        Α' ⊆ B')
    (habove : ∀ {Q S : PathElems}, π = ⟨i, Q⟩ → S ≠ [] → P = Q ++ S →
      Write v S (.shrLoan vw ℓ' βw cur) v₁ → Read v S cur →
      ∃ B' ρ_e, Env.NestedPath i P π_e ρ_e ∧ OuterSharedLoans Γ Ω₁ B π v₁ Ps B' ρ_e ∧
        Α' ⊆ B') :
    ∃ B' ρ_e, Env.NestedPath i P π_e ρ_e ∧ OuterSharedLoans Γ Ω₁ B ρ v₁ Ps B' ρ_e ∧
      Α' ⊆ B' := by
  cases hc with
  | same hn hna => exact hsame hAB hn hna
  | atCut hπ hρ hv hv₁ =>
      subst hπ hρ hv₁ hv
      have hB : Α ⊆ (if vw then insert βw B else B) := by
        cases vw with
        | false => exact hAB
        | true => exact hAB.trans (Finset.subset_insert _ _)
      obtain ⟨B', ρ_e, hn, hp, hsub⟩ := hsame hB HwCorr.cut_inner.1 HwCorr.cut_inner.2
      exact ⟨B', ρ_e, hn, .enterSharedLoan rfl hp, hsub⟩
  | above hπ hρ hS hP hw hr =>
      subst hπ hρ
      exact habove rfl hS hP hw hr

variable (hl : Ω.lookup i = some root) (hcur : Read root P cur)
  (hwrite : Write root P (.shrLoan vw ℓ' βw cur) out)
include hl hcur hwrite

/-- **Forward transport of an `OuterSharedLoans` walk through the hidden wrap**, from a
    larger starting set: the walk crosses the inserted hidden loan with `enterSharedLoan`
    (set unchanged) and reaches the corresponding path with a larger set. -/
theorem OuterSharedLoans.hwrap_fwd {Γ : LftCtx} {Α Α' : BC.LftSet} {π π_e : Path}
    {v : Value} {Ps : Projs} (h : OuterSharedLoans Γ Ω Α π v Ps Α' π_e) :
    ∀ {ρ : Path} {v₁ : Value} {B : BC.LftSet}, Α ⊆ B →
      HwCorr i P cur (.shrLoan vw ℓ' βw cur) π v ρ v₁ →
      ∃ B' ρ_e, Env.NestedPath i P π_e ρ_e ∧
        OuterSharedLoans Γ (Ω.update i out) B ρ v₁ Ps B' ρ_e ∧ Α' ⊆ B' := by
  induction h with
  | base hP =>
      intro ρ v₁ B hAB hc
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn _ => ⟨_, _, hn, .base hP, hB₀⟩)
        (fun hπ hS hPeq _ _ => ?_)
      subst hπ
      exact ⟨B, _, HwCorr.above_base hPeq hS, .base hP, hAB⟩
  | ifThenElse hv _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .ifThenElse rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | ifThenElse h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .ifThenElse rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .derefBox rfl hP hp, hsub⟩
      · subst hπ
        cases hw with
        | derefBox h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .derefBox rfl hP hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih (BC.LftSet.filterLe_mono hB₀)
          (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .derefMutBorrow rfl hP hp, hsub⟩
      · subst hπ
        cases hw with
        | derefMutBorrow h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih (BC.LftSet.filterLe_mono hAB) (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .derefMutBorrow rfl hP hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | @enterSharedLoan Α _ _ _ _ _ vis _ α _ hv _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      have hins : ∀ {X : BC.LftSet}, Α ⊆ X →
          (if vis then insert α Α else Α) ⊆ (if vis then insert α X else X) := by
        intro X hX
        cases vis with
        | false => exact hX
        | true => exact Finset.insert_subset_insert _ hX
      have hAB' := hins hAB
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih (hins hB₀) (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterSharedLoan rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | shrLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB' (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterSharedLoan rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterVirtualMutLoan hv _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterVirtualMutLoan rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | virtualMutLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterVirtualMutLoan rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterFakeMutLoan hv _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterFakeMutLoan rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | fakeMutLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterFakeMutLoan rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hv hb _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun _ _ _ => ?_) (fun _ hS _ hw _ => ?_)
      · obtain ⟨ρ', u₁, hc', hr'⟩ := Env.hwrap_corr_fwd hl hcur hwrite hb
        obtain ⟨ρ'', vc₁, hrb', hcc⟩ := HwCorr.cmb_fwd hc' hr'
        obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih (subset_refl _) hcc
        exact ⟨B', ρ_e, hne, .cyclicMutLoan rfl hrb' hp, hsub⟩
      · cases hw with
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | cyclicResBorrow hv hP hrl _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun _ _ _ => ?_) (fun _ hS _ hw _ => ?_)
      · obtain ⟨ρ', u₁, hc', hr'⟩ := Env.hwrap_corr_fwd hl hcur hwrite hrl
        obtain ⟨ρ'', vc₁, hrl', hcc⟩ := HwCorr.crl_fwd hc' hr'
        obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih (subset_refl _) hcc
        exact ⟨B', ρ_e, hne, .cyclicResBorrow rfl hP hrl' hp, hsub⟩
      · cases hw with
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterVirtualBottom hv _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterVirtualBottom rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | bot h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterVirtualBottom rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterActivatedResBorrow hv _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterActivatedResBorrow rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | activatedResBorrow h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterActivatedResBorrow rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterResLoan hv _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih (BC.LftSet.filterLe_mono hB₀)
          (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterResLoan rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | resLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih (BC.LftSet.filterLe_mono hAB) (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterResLoan rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterActivatedResLoan hv _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterActivatedResLoan rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | activatedResLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterActivatedResLoan rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterGhost hv _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .enterGhost rfl hp, hsub⟩
      · subst hπ
        cases hw with
        | ghost h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
              ih hAB (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨B', ρ_e, hne, .enterGhost rfl hp, hsub⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ _ _ _ vs j _ _ hv hg hP _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .fieldTuple rfl hg hP hp, hsub⟩
      · subst hπ
        cases hw with
        | @fieldTuple _ _ _ _ c₁ _ j' _ _ h1 h2 h3 h4 hw' =>
            cases h1
            subst h4
            by_cases hj : j = j'
            · subst hj
              rw [hg] at h2
              cases h2
              obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
                ih hAB (HwCorr.above_child hPeq h3 hr hg hw')
              refine ⟨B', ρ_e, hne, .fieldTuple rfl ?_ hP hp, hsub⟩
              simp [(List.getElem?_eq_some_iff.mp hg).1]
            · obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
                ih hAB (HwCorr.above_other hPeq h3 (by simpa using hj))
              refine ⟨B', ρ_e, hne, .fieldTuple rfl ?_ hP hp, hsub⟩
              rw [List.getElem?_set_ne (Ne.symm hj)]
              exact hg
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ _ υs _ f _ _ hv hg hP _ ih =>
      intro ρ v₁ B hAB hc
      subst hv
      refine HwCorr.fwd_elim_outer hAB hc (fun hB₀ hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨B', ρ_e, hne, hp, hsub⟩ := ih hB₀ (HwCorr.same_child hn hna _)
        exact ⟨B', ρ_e, hne, .fieldAdt rfl hg hP hp, hsub⟩
      · subst hπ
        cases hw with
        | @fieldAdt _ _ _ _ c₁ _ _ _ _ _ _ _ f' _ _ h1 h2 h3 h4 hw' =>
            cases h1
            subst h4
            by_cases hj : f = f'
            · subst hj
              rw [hg] at h2
              cases h2
              obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
                ih hAB (HwCorr.above_child hPeq h3 hr hg hw')
              refine ⟨B', ρ_e, hne, .fieldAdt rfl ?_ hP hp, hsub⟩
              simp [(List.getElem?_eq_some_iff.mp hg).1]
            · obtain ⟨B', ρ_e, hne, hp, hsub⟩ :=
                ih hAB (HwCorr.above_other hPeq h3 (by simpa using hj))
              refine ⟨B', ρ_e, hne, .fieldAdt rfl ?_ hP hp, hsub⟩
              rw [List.getElem?_set_ne (Ne.symm hj)]
              exact hg
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *

/-- A childless value of the result of the wrap is a value of the source at the related
    path. -/
theorem Env.hwrap_leaf_origin' {ρ : Path} {w : Value}
    (hr : EnvRead (Ω.update i out) ρ w) (hleaf : ∀ e, w.childAt e = none) :
    ∃ σ, Env.NestedPath i P σ ρ ∧ EnvRead Ω σ w := by
  obtain ⟨σ, u, hc, hr₀⟩ := Env.hwrap_corr_back hl hcur hwrite hr
  cases hc with
  | same hn _ => exact ⟨σ, hn, hr₀⟩
  | atCut _ _ _ hv₁ =>
      subst hv₁
      have h := hleaf .loan
      simp [Value.childAt] at h
  | above _ _ hS _ hw _ =>
      obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hS
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hw.readback
      simp [hleaf e] at hc

/-- A cyclic value of the result of the wrap has a source value with the same cyclic head. -/
theorem Env.hwrap_cycleHead_origin {ρ : Path} {w : Value}
    (hr : EnvRead (Ω.update i out) ρ w) (hw : w.cycleHead ≠ none) :
    ∃ σ u, EnvRead Ω σ u ∧ u.cycleHead = w.cycleHead := by
  obtain ⟨σ, u, hc, hr₀⟩ := Env.hwrap_corr_back hl hcur hwrite hr
  cases hc with
  | same _ _ => exact ⟨σ, _, hr₀, rfl⟩
  | atCut _ _ _ hv₁ =>
      subst hv₁
      simp [Value.cycleHead] at hw
  | above _ _ hS _ hW _ => exact ⟨σ, u, hr₀, hW.cycleHead_eq hS⟩

/-- **The wrap preserves `cyclic_sets_covered`** (hidden or visible loan). The halves of a
    cyclic pair of the result come from a pair of the source with the same head, the anchors
    (childless) at the related paths, and the source's anchor walk transports with a larger
    set (`OuterSharedLoans.hwrap_fwd`). -/
theorem CyclicSetsCovered.hwrap {Γ : LftCtx} (h : CyclicSetsCovered Γ Ω) :
    CyclicSetsCovered Γ (Ω.update i out) := by
  constructor
  case left =>
    intro ρ_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c ρ_l vis α τ_f τs hb hl'
    obtain ⟨σ_l, hnl, hl₀⟩ := Env.hwrap_leaf_origin' hl hcur hwrite hl' (fun _ => rfl)
    obtain ⟨σ_b, u, hb₀, hu⟩ :=
      Env.hwrap_cycleHead_origin hl hcur hwrite hb (by simp [Value.cycleHead])
    obtain ⟨β', p₀, p, c₀, c', v', rfl⟩ := Value.cycleHead_cmb hu
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcov⟩ :=
      h.1 σ_b ℓ Α_c β' p₀ p c₀ c' v' σ_l vis α τ_f τs hb₀ hl₀
    obtain ⟨ρ_src, w_src, hcorr, hr'⟩ := Env.hwrap_corr_fwd hl hcur hwrite hsrc
    obtain ⟨B', ρ_e, hne, hwalk', hsub⟩ :=
      OuterSharedLoans.hwrap_fwd hl hcur hwrite hwalk (subset_refl _) hcorr
    rw [hne.functional hnl] at hwalk'
    exact ⟨ρ_src, w_src, P_src, B', hr', hwalk',
      CyclicSetsCovered.clause_retarget hcov (fun β hβ => Or.inl (hsub hβ))⟩
  case right =>
    intro ρ_l vis ℓ Α_c β₀ β τ_f τs v_c ρ_b β_b τ_b_0 τ_b τ_p τs' hl' hb
    obtain ⟨σ_b, hnb, hb₀⟩ := Env.hwrap_leaf_origin' hl hcur hwrite hb (fun _ => rfl)
    obtain ⟨σ_l, u, hl₀, hu⟩ :=
      Env.hwrap_cycleHead_origin hl hcur hwrite hl' (by simp [Value.cycleHead])
    obtain ⟨vis', β', f', ts', c', rfl⟩ := Value.cycleHead_crl hu
    obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcov⟩ :=
      h.2 σ_l vis' ℓ Α_c β₀ β' f' ts' c' σ_b β_b τ_b_0 τ_b τ_p τs' hl₀ hb₀
    obtain ⟨ρ_src, w_src, hcorr, hr'⟩ := Env.hwrap_corr_fwd hl hcur hwrite hsrc
    obtain ⟨B', ρ_e, hne, hwalk', hsub⟩ :=
      OuterSharedLoans.hwrap_fwd hl hcur hwrite hwalk (subset_refl _) hcorr
    rw [hne.functional hnb] at hwalk'
    exact ⟨ρ_src, w_src, P_src, B', hr', hwalk',
      CyclicSetsCovered.clause_retarget hcov
        (fun δ hδ => Or.inl (BC.LftSet.filterLe_mono hsub hδ))⟩

/-- An ADT value of the result of the hidden wrap is an ADT value of the source with the same
    header and hidden list, at the related path: nested (off the strict ancestors of the cut)
    or the same path strictly above the cut. -/
theorem Env.hwrap_adt_origin {ρ : Path} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime}
    (hr : EnvRead (Ω.update i out) ρ (.adt T n cons αs? τs vs ηs)) :
    ∃ σ vs₀, EnvRead Ω σ (.adt T n cons αs? τs vs₀ ηs) ∧
      ((Env.NestedPath i P σ ρ ∧ Env.NotAboveCut i P σ) ∨
        (ρ = σ ∧ ∃ Q S, σ = ⟨i, Q⟩ ∧ S ≠ [] ∧ P = Q ++ S)) := by
  obtain ⟨σ, u, hc, hr₀⟩ := Env.hwrap_corr_back hl hcur hwrite hr
  cases hc with
  | same hn hna => exact ⟨σ, vs, hr₀, .inl ⟨hn, hna⟩⟩
  | atCut _ _ _ h => cases h
  | above hπ hρ hS hP hw _ =>
      subst hπ hρ
      cases hw with
      | fieldAdt h1 _ _ h4 _ =>
          subst h1
          cases h4
          exact ⟨_, _, hr₀, .inr ⟨rfl, _, _, rfl, hS, hP⟩⟩
      | base h1 _ => exact (hS h1).elim
      | _ => simp only [reduceCtorEq] at *

omit hl hcur hwrite in
/-- A strict ancestor of the cut is above the cut. -/
private theorem not_notAboveCut {Q S : PathElems} (hS : S ≠ []) :
    ¬ Env.NotAboveCut i (Q ++ S) ⟨i, Q⟩ :=
  fun h => h ⟨rfl, List.prefix_append Q S, fun he => hS (by simpa using he.symm)⟩

/-- **The hidden wrap preserves `hidden_wf`**: the ADT values of the result are those of the
    source (`Env.hwrap_adt_origin`), at distinct paths when they are at distinct paths of the
    result; the wrap changes neither the hidden lifetimes of the written root
    (`Write.hiddenAdt_congr`) nor its BC view (`Write.toBC_congr`). -/
theorem HiddenWf.hwrap {D : BC.DeclCtx} {Γ : LftCtx}
    (hvw : vw = false ∨ ∀ a, βw = some a → a ∉ Γ.hidden) (h : HiddenWf D Γ Ω) :
    HiddenWf D Γ (Ω.update i out) := by
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed⟩ := h
  refine ⟨fun π T n cons αs? τs vs ηs hr => ?_, ⟨fun π T n cons αs? τs vs ηs hr => ?_,
    fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_⟩
  case refine_1 =>
    obtain ⟨σ, vs₀, hr₀, -⟩ := Env.hwrap_adt_origin hl hcur hwrite hr
    exact hdecl σ T n cons αs? τs vs₀ ηs hr₀
  case refine_2 =>
    obtain ⟨σ, vs₀, hr₀, -⟩ := Env.hwrap_adt_origin hl hcur hwrite hr
    exact hnodup σ T n cons αs? τs vs₀ ηs hr₀
  case refine_3 =>
    obtain ⟨σ, vs₀, hr₀, hpos⟩ := Env.hwrap_adt_origin hl hcur hwrite hr
    obtain ⟨σ', vs₀', hr₀', hpos'⟩ := Env.hwrap_adt_origin hl hcur hwrite hr'
    refine hdisj σ σ' T T' n n' cons cons' αs? αs'? τs τs' vs₀ vs₀' ηs ηs' hr₀ hr₀' ?_
    intro hσ
    subst hσ
    apply hne
    rcases hpos with ⟨hn, hna⟩ | ⟨hρ, Q, S, hQ, hS, hP⟩
    case inl =>
      rcases hpos' with ⟨hn', -⟩ | ⟨-, Q', S', hQ', hS', hP'⟩
      case inl => exact hn.functional hn'
      case inr =>
        subst hQ' hP'
        exact (not_notAboveCut hS' hna).elim
    case inr =>
      rcases hpos' with ⟨-, hna'⟩ | ⟨hρ', -⟩
      case inl =>
        subst hQ hP
        exact (not_notAboveCut hS hna').elim
      case inr => exact hρ.trans hρ'.symm
  case refine_4 =>
    have hroot := Env.hiddenOf_toFinset_subset_iff.mp hsub
    refine Env.hiddenOf_toFinset_subset_iff.mpr (fun j w hl' => ?_)
    by_cases hj : j = i
    case pos =>
      subst hj
      rw [Env.lookup_update_self hl] at hl'
      cases hl'
      intro x hx
      rcases hwrite.mem_hiddenOf hcur (Multiset.mem_toFinset.mp hx) with hx | hx
      case inl => exact hroot j root hl (Multiset.mem_toFinset.mpr hx)
      case inr =>
        have hx' : x ∈ cur.hiddenOf := by
          simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
        exact hroot j root hl (Multiset.mem_toFinset.mpr (Multiset.mem_of_le hcur.hiddenOf_le hx'))
    case neg =>
      rw [Env.lookup_update_ne (Ne.symm hj)] at hl'
      exact hroot j w hl'
  case refine_5 =>
    intro x w hm
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨⟨b, r⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hl
    simp only at heq
    subst heq
    rw [Env.bindings_update Ω i out hget] at hj
    by_cases hji : j = i
    case pos =>
      subst hji
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hj
      cases hj
      rcases hvw with rfl | hvw
      case inl =>
        rw [hwrite.toBC_congr hcur (by simp only [Value.toBC])]
        exact hnamed x _ (List.mem_of_getElem? hget)
      case inr =>
        have hsub' : (Value.shrLoan vw ℓ' βw cur).toBC.lifetimes ⊆
            cur.toBC.lifetimes ∪ BC.LftVar.freeLifetimes βw := by
          cases vw with
          | false =>
              simp only [Value.toBC]
              exact Finset.subset_union_left
          | true =>
              simp only [Value.toBC, BC.Value.lifetimes]
              rw [Finset.union_comm]
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨ha, hah⟩ := Finset.mem_inter.mp ha
        rcases Finset.mem_union.mp (hwrite.toBC_lifetimes_subset_union hcur hsub' ha) with ha | ha
        case inl =>
          have h0 := hnamed x _ (List.mem_of_getElem? hget)
          exact Finset.notMem_empty a (h0 ▸ Finset.mem_inter.mpr ⟨ha, hah⟩)
        case inr =>
          cases βw with
          | none => simp at ha
          | some b =>
              simp at ha
              subst ha
              exact hvw _ rfl hah
    case neg =>
      rw [List.getElem?_set_ne (Ne.symm hji)] at hj
      exact hnamed x w (List.mem_of_getElem? hj)

/-- A logical read transports along the wrap: from a start equal to the source value or the
    source value wrapped below it, to an end equal to the old end or the old end wrapped strictly
    below its root. -/
theorem HiddenLogicalRead.hwrap {Γ : BC.LftCtx} {«λ» : Lifetime} {a a' r : Value}
    (h : HiddenLogicalRead Γ Ω «λ» a r)
    (hR : a' = a ∨ ∃ S, Read a S cur ∧ Write a S (.shrLoan vw ℓ' βw cur) a') :
    ∃ r', HiddenLogicalRead Γ (Ω.update i out) «λ» a' r' ∧
      (r' = r ∨ ∃ S, S ≠ [] ∧ Read r S cur ∧ Write r S (.shrLoan vw ℓ' βw cur) r') := by
  -- At the start of a segment, the value of the result is the source value, or the source value
  -- wrapped below `S` (possibly at its root); at the end of a segment, strictly below the root.
  let Rs : Value → Value → Prop := fun a a' =>
    a' = a ∨ ∃ S, Read a S cur ∧ Write a S (.shrLoan vw ℓ' βw cur) a'
  let Re : Value → Value → Prop := fun a a' =>
    a' = a ∨ ∃ S, S ≠ [] ∧ Read a S cur ∧ Write a S (.shrLoan vw ℓ' βw cur) a'
  have hseg : ∀ {a a' r : Value} {Pc : PathElems}, Rs a a' → Read a Pc r →
      HiddenPathConds Γ «λ» a Pc →
      ∃ P' r', Read a' P' r' ∧ HiddenPathConds Γ «λ» a' P' ∧ Re r r' := by
    intro a a' r Pc hR hread hP
    obtain ⟨hcmb, hcrl, hmb, hrl⟩ := hP
    rcases hR with rfl | ⟨S, hS, hW⟩
    case inl => exact ⟨Pc, r, hread, ⟨hcmb, hcrl, hmb, hrl⟩, .inl rfl⟩
    case inr =>
      obtain ⟨R, w', hR, hreadR, hw'⟩ := Write.hwrap_forward hS hW hread
      refine ⟨R, w', hreadR, ⟨?_, ?_, ?_, ?_⟩, hw'⟩
      case refine_1 =>
        intro P₁ P₂ ℓ'' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hP hb
        rcases Write.hwrap_origin hS hW hb with ⟨-, hx⟩ | ⟨Q₁, w₀, hQ₁, hb₀, hrel⟩
        case inl => cases hx
        case inr =>
          have hb₀' : ∃ v_c₀, Read a Q₁ (.cyclicMutBorrow ℓ'' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c₀) := by
            rcases hrel with rfl | ⟨S', hS', -, hW'⟩
            case inl => exact ⟨v_c, hb₀⟩
            case inr =>
              obtain ⟨c₀, rfl⟩ := hW'.hwrap_cyclicMutBorrow_target_eq hS'
              exact ⟨c₀, hb₀⟩
          obtain ⟨v_c₀, hb₀⟩ := hb₀'
          obtain ⟨P₂', hP'⟩ := NestedPath.step_back hR hQ₁ hP
          exact hcmb Q₁ P₂' ℓ'' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c₀ hP' hb₀
      case refine_2 =>
        intro P₁ P₂ vis' ℓ'' Α_c β₀ β τ_f τs' v_c hP hb
        rcases Write.hwrap_origin hS hW hb with ⟨-, hx⟩ | ⟨Q₁, w₀, hQ₁, hb₀, hrel⟩
        case inl => cases hx
        case inr =>
          have hb₀' : ∃ v_c₀, Read a Q₁ (.cyclicResLoan vis' ℓ'' Α_c β₀ β τ_f τs' v_c₀) := by
            rcases hrel with rfl | ⟨S', hS', -, hW'⟩
            case inl => exact ⟨v_c, hb₀⟩
            case inr =>
              obtain ⟨c₀, rfl⟩ := hW'.hwrap_cyclicResLoan_target_eq hS'
              exact ⟨c₀, hb₀⟩
          obtain ⟨v_c₀, hb₀⟩ := hb₀'
          obtain ⟨P₂', hP'⟩ := NestedPath.step_back hR hQ₁ hP
          exact hcrl Q₁ P₂' vis' ℓ'' Α_c β₀ β τ_f τs' v_c₀ hP' hb₀
      case refine_3 =>
        intro P₁ P₂ ℓ'' α₀ α τ_p_0 τ_p v_c hP hb
        rcases Write.hwrap_origin hS hW hb with ⟨-, hx⟩ | ⟨Q₁, w₀, hQ₁, hb₀, hrel⟩
        case inl => cases hx
        case inr =>
          have hb₀' : ∃ v_c₀, Read a Q₁ (.mutBorrow ℓ'' α₀ α τ_p_0 τ_p v_c₀) := by
            rcases hrel with rfl | ⟨S', hS', -, hW'⟩
            case inl => exact ⟨v_c, hb₀⟩
            case inr =>
              obtain ⟨c₀, rfl⟩ := hW'.hwrap_mutBorrow_target hS'
              exact ⟨c₀, hb₀⟩
          obtain ⟨v_c₀, hb₀⟩ := hb₀'
          obtain ⟨P₂', hP'⟩ := NestedPath.step_back hR hQ₁ hP
          exact hmb Q₁ P₂' ℓ'' α₀ α τ_p_0 τ_p v_c₀ hP' hb₀
      case refine_4 =>
        intro P₁ P₂ res ℓ'' α₀ α τ_p v_c vis' β₀ β τ_f τs' hP hb
        rcases Write.hwrap_origin hS hW hb with ⟨-, hx⟩ | ⟨Q₁, w₀, hQ₁, hb₀, hrel⟩
        case inl => cases hx
        case inr =>
          have hb₀' : ∃ v_c₀, Read a Q₁ (.resLoan res ℓ'' α₀ α τ_p v_c₀ vis' β₀ β τ_f τs') := by
            rcases hrel with rfl | ⟨S', hS', -, hW'⟩
            case inl => exact ⟨v_c, hb₀⟩
            case inr =>
              obtain ⟨c₀, rfl⟩ := hW'.hwrap_resLoan_target hS'
              exact ⟨c₀, hb₀⟩
          obtain ⟨v_c₀, hb₀⟩ := hb₀'
          obtain ⟨P₂', hP'⟩ := NestedPath.step_back hR hQ₁ hP
          exact hrl Q₁ P₂' res ℓ'' α₀ α τ_p v_c₀ vis' β₀ β τ_f τs' hP' hb₀
  have hcml : ∀ {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {w' : Value},
      Re (.cyclicMutLoan vis ℓ Α α τ_f τs) w' →
      ∃ vis' Α' α' τ_f' τs', w' = .cyclicMutLoan vis' ℓ Α' α' τ_f' τs' := by
    intro vis ℓ Α α τ_f τs w' hR
    rcases hR with rfl | ⟨S, hS, hrS, -⟩
    case inl => exact ⟨vis, Α, α, τ_f, τs, rfl⟩
    case inr =>
      obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hS
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hrS
      simp [Value.childAt] at hd
  have hcmb : ∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ π' Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c',
        EnvRead (Ω.update i out) π'
          (.cyclicMutBorrow ℓ Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c') ∧ Rs v_c v_c' := by
    intro π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hb
    obtain ⟨ρ', w', -, hr', hw'⟩ := Env.hwrap_forward hl hcur hwrite hb
    rcases hw' with rfl | ⟨S, hS, hrS, hw⟩
    case inl => exact ⟨ρ', Α, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hr', .inl rfl⟩
    case inr =>
      obtain ⟨c', rfl, hrel⟩ := hw.hwrap_cyclicMutBorrow_source hrS hS
      exact ⟨ρ', Α, β, τ_p_0, τ_p, τ_c_0, τ_c, c', hr', .inr hrel⟩
  have hcrb : ∀ {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} {w' : Value},
      Re (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) w' →
      ∃ Α' β' τ_f_0' τ_f' τ_p' τs', w' = .cyclicResBorrow ℓ Α' (id β₀) β' τ_f_0' τ_f' τ_p' τs' := by
    intro ℓ Α β₀ β τ_f_0 τ_f τ_p τs w' hR
    rcases hR with rfl | ⟨S, hS, hrS, -⟩
    case inl => exact ⟨Α, β, τ_f_0, τ_f, τ_p, τs, rfl⟩
    case inr =>
      obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hS
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hrS
      simp [Value.childAt] at hd
  have hcrl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
      ∃ π' vis' Α' β' τ_f' τs' v_c',
        EnvRead (Ω.update i out) π' (.cyclicResLoan vis' ℓ Α' (id β₀) β' τ_f' τs' v_c') ∧
        Rs v_c v_c' := by
    intro π vis ℓ Α β₀ β τ_f τs v_c hl'
    obtain ⟨ρ', w', -, hr', hw'⟩ := Env.hwrap_forward hl hcur hwrite hl'
    rcases hw' with rfl | ⟨S, hS, hrS, hw⟩
    case inl => exact ⟨ρ', vis, Α, β, τ_f, τs, v_c, hr', .inl rfl⟩
    case inr =>
      obtain ⟨c', rfl, hrel⟩ := hw.hwrap_cyclicResLoan_source hrS hS
      exact ⟨ρ', vis, Α, β, τ_f, τs, c', hr', .inr hrel⟩
  exact h.transport id Rs Re (fun _ h => h) hseg hcml hcmb hcrb hcrl hR

/-- **The wrap preserves `hidden_constraints_valid`** (hidden or visible loan): the justifying shared loan, the
    ADT value below it and the mutable borrows / reserved loans on the way are found at the
    related paths with the same lifetimes (the inserted hidden loan is neither). -/
theorem HiddenConstraintsValid.hwrap {Γ : LftCtx} (h : HiddenConstraintsValid Γ Ω) :
    HiddenConstraintsValid Γ (Ω.update i out) := by
  intro c hc
  obtain ⟨v_l, v, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hroot, hlog⟩ := h c hc
  obtain ⟨c', hroot', hc'⟩ : ∃ c', HiddenRoot Γ (Ω.update i out) c.shorter c' ∧
      (c' = v_l ∨ ∃ S, Read v_l S cur ∧ Write v_l S (.shrLoan vw ℓ' βw cur) c') := by
    cases hroot with
    | sharedLoan hr hle =>
        obtain ⟨ρ', c', hr', hc'⟩ := Env.hwrap_shrLoan_forward hl hcur hwrite hr
        exact ⟨c', .sharedLoan hr' hle, hc'⟩
    | anon hm =>
        rcases Env.mem_bindings_update_of_mem (v := out) hl hm with hm' | ⟨rfl, hm'⟩
        · exact ⟨v_l, .anon hm', .inl rfl⟩
        · exact ⟨out, .anon hm', .inr ⟨P, hcur, hwrite⟩⟩
    | bot hr =>
        obtain ⟨ρ, w', -, hr', hw'⟩ := Env.hwrap_forward hl hcur hwrite hr
        rcases hw' with rfl | ⟨S, hS, hrS, hwS⟩
        · exact ⟨v_l, .bot hr', .inl rfl⟩
        · cases hwS with
          | base hS' _ => exact (hS hS').elim
          | bot hv hp hout hi =>
              cases hv
              subst hp hout
              exact ⟨_, .bot hr', .inr ⟨_, hrS.after_child rfl, hi⟩⟩
          | _ => simp_all
  obtain ⟨x, hx, hRx⟩ := hlog.hwrap hl hcur hwrite hc'
  have hadt : ∃ vs', x = .adt T n cons αs? τs vs' ηs := by
    rcases hRx with rfl | ⟨S', hS', -, hW'⟩
    case inl => exact ⟨vs, rfl⟩
    case inr =>
      cases hW' with
      | fieldAdt h1 _ _ h4 _ =>
          cases h1
          subst h4
          exact ⟨_, rfl⟩
      | base h1 _ => exact (hS' h1).elim
      | _ => simp only [reduceCtorEq] at *
  obtain ⟨vs', rfl⟩ := hadt
  exact ⟨c', _, ⟨T, n, cons, αs?, τs, vs', ηs, rfl, hη⟩, hroot', hx⟩

/-- **The positional bounds survive the wrap**: the bounding shared loan is found at the related
    path, and the logical read from it transports along the wrap to the shared loan of the
    result with the same identifier, which is the image of the old one. -/
theorem Value.BoundAtLoan.hwrap {U : List (Option Lifetime)} {ρ : Path} {vis : Bool}
    {ℓ : LoanId} {β : Option Lifetime} {v_l c' : Value}
    (huniq : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead (Ω.update i out) π v → EnvRead (Ω.update i out) π' v' →
      v.loanId = some ℓ → v'.loanId = some ℓ → π' = π)
    (hl' : EnvRead (Ω.update i out) ρ (.shrLoan vis ℓ β c'))
    (h : Value.BoundAtLoan Ω U (.shrLoan vis ℓ β v_l)) :
    Value.BoundAtLoan (Ω.update i out) U (.shrLoan vis ℓ β c') := by
  obtain ⟨π_o, vis_o, ℓ_o, ρ_o, w, hr, hρo, hlog⟩ := h
  obtain ⟨ρ_o', w', hr', hw'⟩ := Env.hwrap_shrLoan_forward hl hcur hwrite hr
  refine ⟨ρ_o', vis_o, ℓ_o, ρ_o, w', hr', hρo, fun Γ ρ' hρ' => ?_⟩
  have hfin : ∀ {x : Value}, HiddenLogicalRead Γ (Ω.update i out) ρ'
      (.shrLoan vis_o ℓ_o ρ_o w') x → x.loanId = some ℓ →
      HiddenLogicalRead Γ (Ω.update i out) ρ' (.shrLoan vis_o ℓ_o ρ_o w')
        (.shrLoan vis ℓ β c') := by
    intro x hx hid
    obtain ⟨π', hπ'⟩ := hx.envRead hr'
    have hπ : ρ = π' := huniq hπ' hl' hid rfl
    subst hπ
    rw [EnvRead.det hπ' hl'] at hx
    exact hx
  rcases (hlog Γ ρ' hρ').of_shrLoan with heq | hlog'
  · cases heq
    exact hfin (.read (Read.base rfl rfl) ShcPath.nil) rfl
  · obtain ⟨x, hx, hRx⟩ := hlog'.hwrap hl hcur hwrite hw'
    have hid : x.loanId = some ℓ := by
      rcases hRx with rfl | ⟨S, hS, hrS, hW⟩
      · rfl
      · obtain ⟨S', c'', rfl, -, -⟩ := hW.hwrap_shrLoan_source hrS hS
        rfl
    exact hfin (HiddenLogicalRead.step (e := .loan) rfl
      (fun _ _ _ _ _ _ _ _ he _ => by cases he) (fun _ _ _ _ _ _ _ _ _ hv => by cases hv)
      (fun _ _ _ _ _ _ he _ => by cases he)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv) hx) hid

end HwOuterWalk

end BorrowCheck.LLBCA

end
