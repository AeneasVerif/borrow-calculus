module

public import BorrowCheck.LLBC.Proofs.Sim.WeakValues
public import BorrowCheck.LLBC.Proofs.Sim.OperandPreservation
public import BorrowCheck.LLBC.Proofs.Sim.ClosedCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem replace_compatible {D : BC.DeclCtx}
    {v v' : Value} {τ : BC.Value} (h : CompatType D v τ)
    (hc : BC.Compat D v.toBC v'.toBC) :
    CompatType D v' τ := hc.symm.trans h

theorem Write.weakWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v out new old : Value} {P : PathElems}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (h : Write v P new out) (hv : v.WeakWellFormed D Δ)
    (hn : new.WeakWellFormed D Δ) (hr : Read v P old)
    (hc : BC.Compat D old.toBC new.toBC) : out.WeakWellFormed D Δ := by
  induction h generalizing old with
  | base hP hout =>
      subst hout
      exact hn
  | var he hP hout hw ih =>
      subst he; subst hP; subst hout
      obtain ⟨τ, hl, ht, hcompat, hchild⟩ := hv
      have hread := hr.after_child rfl
      have hchild' := ih hchild hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hchild) hc
      exact ⟨τ, hl, ht, replace_compatible hcompat hcomp, hchild'⟩
  | derefBox he hP hout hw ih | fakeMutLoan he hP hout hw ih
  | shrLoan he hP hout hw ih =>
      subst he; subst hP; subst hout
      simp only [Value.WeakWellFormed] at hv ⊢
      exact ih hv hn (hr.after_child rfl) hc
  | derefMutBorrow he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.2.1 hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hv.2.1) hc
      exact ⟨replace_compatible hv.1 hcomp, hchild', hv.2.2⟩
  | deadMutBorrow he hP hout hw ih | cyclicMutBorrow he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.2.2.1 hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hv.2.2.1) hc
      exact ⟨hv.1, replace_compatible hv.2.1 hcomp, hchild', hv.2.2.2⟩
  | deadShrBorrow he hP hout hw ih | bot he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.2.1 hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hv.2.1) hc
      exact ⟨replace_compatible hv.1 hcomp, hchild', hv.2.2⟩
  | virtualMutLoan he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.1 hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hv.1) hc
      exact ⟨hchild', replace_compatible hv.2.1 hcomp, hv.2.2⟩
  | fieldTuple he hg hP hout hw ih =>
      subst he; subst hP; subst hout
      simp only [Value.WeakWellFormed] at hv ⊢
      exact hv.set (ih (hv.get hg) hn (hr.after_child (by simp [Value.childAt, hg])) hc)
  | @fieldAdt v new out vi vi' T tag cons αs ts vs i P Q he hg hP hout hw ih =>
      subst he; subst hP; subst hout
      obtain ⟨hheader, hvs, htype⟩ := hv
      have hchild := hvs.get hg
      have hread : Read vi Q old := hr.after_child (by simp [Value.childAt, hg])
      have hchild' := ih hchild hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hchild) hc
      obtain ⟨Td, hd, hα, ht, hindex, hfields⟩ := hheader
      refine ⟨⟨Td, hd, hα, ht, hindex, ?_⟩, hvs.set hchild', htype⟩
      intro τf he
      obtain ⟨hlen, hf⟩ := hfields τf he
      refine ⟨by simpa only [List.length_set] using hlen, ?_⟩
      intro j hj hjf
      have hjv : j < vs.length := by simpa only [List.length_set] using hj
      by_cases hji : j = i
      · subst j
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hg
        have hbefore := hf i hi hjf
        rw [hget] at hbefore
        simpa only [List.getElem_set_self] using replace_compatible hbefore hcomp
      · simpa only [List.getElem_set, if_neg (Ne.symm hji)] using hf j hjv hjf

theorem EnvRead.weak_value {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead Ω π v) (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) :
    v.WeakWellFormed D Δ := by
  cases h with
  | base hl hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact (hw _ hb).read hr

theorem EnvWrite.weak_bindings {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {new old : Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (h : EnvWrite Ω π new Ω') (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (hn : new.WeakWellFormed D Δ) (hr : EnvRead Ω π old)
    (hc : BC.Compat D old.toBC new.toBC) :
    ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ := by
  cases h with
  | @base root out hl hwrite hΩ =>
      subst Ω'
      cases hr with
      | @base root' hl' hread =>
          have he : root' = root := Option.some.inj (hl'.symm.trans hl)
          subst root'
          have hroot : root.WeakWellFormed D Δ :=
            (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl)).weak_value hw
          have hout := hwrite.weakWellFormed hD hΔ hroot hn hread hc
          intro p hp
          rcases Env.mem_bindings_update Ω π.pos out p hp with hp | ⟨he, rest⟩
          · exact hw p hp
          · rw [he]
            exact hout

theorem EnvWrite.weak_move {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v : Value} {τ : BC.Value}
    (hs : LLBC.SimInv D Δ Γ Ω) (hp : Place Γ Ω p .mut v π)
    (hc : BC.Compat D v.toBC τ) (hw : EnvWrite Ω π (.bot none τ) Ω') :
    LLBC.SimInv D Δ Γ (Env.consAnon v Ω') := by
  have hv := hs.1.read hp.read_at_output
  have hτ := (BC.Compat.wellFormed_iff hs.1.declsWf hc).mp hv.toBC
  have hbot : (Value.bot none τ).WeakWellFormed D Δ := hτ
  have hcomp : BC.Compat D v.toBC (Value.bot none τ).toBC := by
    simp only [Value.toBC]
    exact hc.trans (BC.Compat.bot rfl (.refl rfl)).symm
  have hb := hw.weak_bindings hs.1.declsWf hs.1.tyVarsWf hs.1.bindingsWf
    hbot hp.read_at_output hcomp
  have hnc := hp.mutable_no_cycle hs.2
  constructor
  · cases hp with
    | @base i root hfind hlook hpe =>
        rcases place_mut_read hpe rfl with ⟨Pi, hpath, hread⟩ | hcycle
        · simp only [List.nil_append] at hpath
          subst π
          cases hw with
          | @base root' out hlook' hwrite hΩ =>
              have he : root' = root := Option.some.inj (hlook'.symm.trans hlook)
              subst root'
              subst Ω'
              refine ⟨hs.1.declsWf, hs.1.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro entry he
                simp only [Env.bindings_consAnon, List.mem_cons] at he
                rcases he with rfl | he
                · exact hv
                · exact hb entry he
              · intro π₀ π₁ ℓ r₀ r₁ hr₀ hr₁ hid₀ hid₁
                obtain ⟨ρ₀, hrel₀, hs₀⟩ := reloc_in_loan hlook hread hwrite hid₀ hr₀
                obtain ⟨ρ₁, hrel₁, hs₁⟩ := reloc_in_loan hlook hread hwrite hid₁ hr₁
                have he := hs.1.loanUnique hs₀ hs₁ hid₀ hid₁
                subst ρ₁
                apply (reloc_read_inj hlook hwrite hrel₀ hrel₁ hr₀ hr₁ ?_ ?_).symm
                · intro value τ he
                  rw [he] at hid₀
                  simp [Value.loanId] at hid₀
                · intro value τ he
                  rw [he] at hid₁
                  simp [Value.loanId] at hid₁
              · intro π₀ π₁ ℓ r₀ r₁ hr₀ hr₁ hid₀ hid₁
                obtain ⟨ρ₀, u₀, hrel₀, hs₀, hi₀⟩ := reloc_in_borrow hlook hread hwrite hid₀ hr₀
                obtain ⟨ρ₁, u₁, hrel₁, hs₁, hi₁⟩ := reloc_in_borrow hlook hread hwrite hid₁ hr₁
                have he := hs.1.borrowUnique hs₀ hs₁ hi₀ hi₁
                subst ρ₁
                apply (reloc_read_inj hlook hwrite hrel₀ hrel₁ hr₀ hr₁ ?_ ?_).symm
                · intro value τ he
                  rw [he] at hid₀
                  simp [Value.mutBorrowId] at hid₀
                · intro value τ he
                  rw [he] at hid₁
                  simp [Value.mutBorrowId] at hid₁
              · intro π_l vis ℓ α₀ α tf ts hl
                obtain ⟨ρ_l, hrel_l, hs_l⟩ := reloc_in_simple hlook hread hwrite
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hl
                obtain ⟨ρ_b, β₀, β, tp, vc, hs_b, ht⟩ := hs.1.mlToMb hs_l
                obtain ⟨π_b, vc', hrel_b, hb⟩ :=
                  reloc_out_mutBorrow hlook hread (.base hlook hwrite rfl) hs_b
                exact ⟨π_b, β₀, β, tp, vc', hb, ht⟩
              · intro π_b ℓ β₀ β tp vc hb
                obtain ⟨ρ_b, vc₀, hrel_b, hs_b⟩ := reloc_in_mutBorrow hlook hread hwrite hb
                obtain ⟨ρ_l, vis, α₀, α, tf, ts, hs_l, ht⟩ := hs.1.mbToMl hs_b
                obtain ⟨π_l, hrel_l, hl⟩ := reloc_out_simple hlook hread
                  (.base hlook hwrite rfl) ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hs_l
                exact ⟨π_l, vis, α₀, α, tf, ts, hl, ht⟩
              · intro π_l vis ℓ α tf ts hl
                obtain ⟨ρ_l, hrel_l, hs_l⟩ := reloc_in_simple hlook hread hwrite
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hl
                obtain ⟨ρ_b, β, tp, tc, vc, hs_b, ht⟩ := hs.1.cmlToCmb hs_l
                obtain ⟨π_b, hrel_b, hb⟩ := reloc_out_simple hlook hread
                  (.base hlook hwrite rfl) ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hs_b
                exact ⟨π_b, β, tp, tc, vc, hb, ht⟩
              · intro π_b ℓ β tp tc vc hb
                obtain ⟨ρ_b, hrel_b, hs_b⟩ := reloc_in_simple hlook hread hwrite
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hb
                obtain ⟨ρ_l, vis, α, tf, ts, hs_l, ht⟩ := hs.1.cmbToCml hs_b
                obtain ⟨π_l, hrel_l, hl⟩ := reloc_out_simple hlook hread
                  (.base hlook hwrite rfl) ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hs_l
                exact ⟨π_l, vis, α, tf, ts, hl, ht⟩
              · intro π_b π_l ℓ P α₀ τ₀ α tv vis β vl hb hl
                obtain ⟨ρ_b, hrel_b, hs_b⟩ := reloc_in_simple hlook hread hwrite
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hb
                obtain ⟨ρ_l, hrel_l, hs_l⟩ := reloc_in_simple hlook hread hwrite
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hl
                obtain ⟨ρ', va, hproj, ht⟩ := hs.1.sbToSl hs_b hs_l
                obtain ⟨π', hrel', hproj'⟩ := hproj.reloc_out hlook hread
                  (.base hlook hwrite rfl) (hrel_l.append .loan)
                exact ⟨π', va, hproj', ht⟩
        · exact (hnc hcycle).elim
  · intro π_l vis ℓ α tf ts hr
    exact Env.ClosedCycles.move_operand hs.2 hp hw hr

theorem Copy.sharedBorrow_origin_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    ∀ {Q ℓ P α₀ τ₀ α τ}, Read v' Q (.shrBorrow ℓ P α₀ τ₀ α τ) →
      ∃ R β₀ σ₀ β σ, Read v R (.shrBorrow ℓ P β₀ σ₀ β σ) ∧ BC.Compat D σ₀ τ₀ := by
  induction h with
  | lit hv hv' =>
      intro Q ℓ P α₀ τ₀ α τ hr
      subst hv'
      have he := (OperandSafety.read_leaf_self (by intro e; simp [Value.childAt]) hr).2
      cases he
  | var hv hv' hcopy hc ih =>
      intro Q ℓ P α₀ τ₀ α τ hr
      subst hv; subst hv'
      obtain ⟨υ, hl, ht, hcompat, hwv⟩ := hw
      cases Q with
      | nil =>
          have he := hr.det (.base rfl rfl)
          cases he
      | cons e Q =>
          obtain ⟨u, hg, hu⟩ := Read.cons_iff.mp hr
          cases e with
          | var =>
              simp only [Value.childAt, Option.some.injEq] at hg
              subst u
              obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hwv hu
              exact ⟨.var :: R, β₀, σ₀, β, σ, .var rfl rfl hb, ht⟩
          | deref => simp [Value.childAt] at hg
          | loan => simp [Value.childAt] at hg
          | bot => simp [Value.childAt] at hg
          | cycle => simp [Value.childAt] at hg
          | field i => simp [Value.childAt] at hg
  | @shrBorrow v v' ℓ P α₀ β α τ₀ τ τ' hv hv' hsub hle =>
      intro Q ℓ₁ P₁ α₁ τ₁ β₁ σ₁ hr
      subst hv; subst hv'
      have he := (OperandSafety.read_leaf_self (by intro e; simp [Value.childAt]) hr).2
      injection he with hℓ hP ha ht hb hs
      subst ℓ₁; subst P₁; subst α₁; subst τ₁; subst β₁; subst σ₁
      exact ⟨[], α₀, τ₀, α, τ, .base rfl rfl, hsub.toCompat hD hw.2.1⟩
  | @tuple v v' vs vs' hv hv' hlen hc ih =>
      intro Q ℓ P α₀ τ₀ α τ hr
      subst hv; subst hv'
      cases Q with
      | nil =>
          have he := hr.det (.base rfl rfl)
          cases he
      | cons e Q =>
          obtain ⟨u, hg, hu⟩ := Read.cons_iff.mp hr
          cases e with
          | field i =>
              simp only [Value.childAt] at hg
              obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
              subst u
              have hiv : i < vs.length := by omega
              obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ :=
                ih i hiv (Values.WeakWellFormed.get hw (List.getElem?_eq_getElem hiv)) hu
              exact ⟨.field i :: R, β₀, σ₀, β, σ,
                .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl hb, ht⟩
          | deref => simp [Value.childAt] at hg
          | loan => simp [Value.childAt] at hg
          | bot => simp [Value.childAt] at hg
          | var => simp [Value.childAt] at hg
          | cycle => simp [Value.childAt] at hg
  | shrLoan hv hc ih =>
      intro Q ℓ P α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .shrLoan rfl rfl hb, ht⟩
  | virtualMutLoanSkip hv hc ih =>
      intro Q ℓ P α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw.1 hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .virtualMutLoan rfl rfl hb, ht⟩
  | fakeMutLoanSkip hv hc ih =>
      intro Q ℓ P α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .fakeMutLoan rfl rfl hb, ht⟩
  | deadMutBorrowSkip hv hc ih =>
      intro Q ℓ P α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw.2.2.1 hr
      exact ⟨.bot :: R, β₀, σ₀, β, σ, .deadMutBorrow rfl rfl hb, ht⟩
  | deadShrBorrowSkip hv hc ih =>
      intro Q ℓ P α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw.2.1 hr
      exact ⟨.bot :: R, β₀, σ₀, β, σ, .deadShrBorrow rfl rfl hb, ht⟩
  | botSkip hv hc ih =>
      intro Q ℓ P α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw.2.1 hr
      exact ⟨.bot :: R, β₀, σ₀, β, σ, .bot rfl rfl hb, ht⟩

private theorem read_added {Ω : Env} {v u : Value} {π : Path}
    (h : EnvRead Ω π u) : EnvRead (Env.consAnon v Ω) (shiftPath π) u := by
  cases π
  exact consAnon_envRead_succ.mpr h

private theorem read_added_noId {Ω : Env} {v u : Value} {π : Path} {ℓ : LoanId}
    (idOf : Value → Option LoanId) (hn : ∀ {P w}, Read v P w → idOf w = none)
    (hid : idOf u = some ℓ) (hr : EnvRead (Env.consAnon v Ω) π u) :
    ∃ ρ, π = shiftPath ρ ∧ EnvRead Ω ρ u := by
  obtain ⟨i, P⟩ := π
  cases i with
  | zero =>
      have he := hn (consAnon_envRead_zero.mp hr)
      rw [he] at hid
      cases hid
  | succ i => exact ⟨⟨i, P⟩, rfl, consAnon_envRead_succ.mp hr⟩

private theorem Env.WeakWellFormed.cons_copied_of_present
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v' : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hw' : v'.WeakWellFormed D Δ)
    (hcopied : OperandSafety.Copied v')
    (hnew : ∀ {Q ℓ P α₀ τ₀ α τ π_l vis β vl},
      Read v' Q (.shrBorrow ℓ P α₀ τ₀ α τ) →
      EnvRead Ω π_l (.shrLoan vis ℓ β vl) →
      ∃ (π' : Path) (va : Value),
        PlaceEval Γ Ω (π_l ++ [PathElem.loan]) vl P .immut va π' ∧ CompatType D va τ₀) :
    (Env.consAnon v' Ω).WeakWellFormed D Δ Γ := by
  have hloan : ∀ {P w}, Read v' P w → w.loanId = none :=
    fun h => (hcopied.read h).loanId
  have hborrow : ∀ {P w}, Read v' P w → w.mutBorrowId = none :=
    fun h => (hcopied.read h).mutBorrowId
  refine ⟨hs.declsWf, hs.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hw'
    · exact hs.bindingsWf p hp
  · intro π₀ π₁ ℓ u₀ u₁ h₀ h₁ hi₀ hi₁
    obtain ⟨ρ₀, rfl, hs₀⟩ := read_added_noId Value.loanId hloan hi₀ h₀
    obtain ⟨ρ₁, rfl, hs₁⟩ := read_added_noId Value.loanId hloan hi₁ h₁
    exact congrArg shiftPath (hs.loanUnique hs₀ hs₁ hi₀ hi₁)
  · intro π₀ π₁ ℓ u₀ u₁ h₀ h₁ hi₀ hi₁
    obtain ⟨ρ₀, rfl, hs₀⟩ := read_added_noId Value.mutBorrowId hborrow hi₀ h₀
    obtain ⟨ρ₁, rfl, hs₁⟩ := read_added_noId Value.mutBorrowId hborrow hi₁ h₁
    exact congrArg shiftPath (hs.borrowUnique hs₀ hs₁ hi₀ hi₁)
  · intro π_l vis ℓ α₀ α τ ts hl
    obtain ⟨ρ_l, he, hs_l⟩ := read_added_noId Value.loanId hloan rfl hl
    obtain ⟨ρ_b, β₀, β, tp, vc, hb, ht⟩ := hs.mlToMb hs_l
    exact ⟨shiftPath ρ_b, β₀, β, tp, vc, read_added hb, ht⟩
  · intro π_b ℓ β₀ β tp vc hb
    obtain ⟨ρ_b, he, hs_b⟩ := read_added_noId Value.mutBorrowId hborrow rfl hb
    obtain ⟨ρ_l, vis, α₀, α, τ, ts, hl, ht⟩ := hs.mbToMl hs_b
    exact ⟨shiftPath ρ_l, vis, α₀, α, τ, ts, read_added hl, ht⟩
  · intro π_l vis ℓ α τ ts hl
    obtain ⟨ρ_l, he, hs_l⟩ := read_added_noId Value.loanId hloan rfl hl
    obtain ⟨ρ_b, β, tp, tc, vc, hb, ht⟩ := hs.cmlToCmb hs_l
    exact ⟨shiftPath ρ_b, β, tp, tc, vc, read_added hb, ht⟩
  · intro π_b ℓ β tp tc vc hb
    obtain ⟨ρ_b, he, hs_b⟩ := read_added_noId Value.mutBorrowId hborrow rfl hb
    obtain ⟨ρ_l, vis, α, τ, ts, hl, ht⟩ := hs.cmbToCml hs_b
    exact ⟨shiftPath ρ_l, vis, α, τ, ts, read_added hl, ht⟩
  · intro π_b π_l ℓ P α₀ τ₀ α τ vis β vl hb hl
    obtain ⟨ρ_l, rfl, hs_l⟩ := read_added_noId Value.loanId hloan rfl hl
    have hroute : ∃ (π' : Path) (va : Value),
        PlaceEval Γ Ω (ρ_l ++ [PathElem.loan]) vl P .immut va π' ∧ CompatType D va τ₀ := by
      obtain ⟨i, Q⟩ := π_b
      cases i with
      | zero =>
          exact hnew (consAnon_envRead_zero.mp hb) hs_l
      | succ i =>
          exact hs.sbToSl (consAnon_envRead_succ.mp hb) hs_l
    obtain ⟨π', va, hp, ht⟩ := hroute
    refine ⟨shiftPath π', va, ?_, ht⟩
    simpa only [shiftPath_append] using hp.consAnon (v₀ := v')

theorem Env.WeakWellFormed.cons_copied {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v' : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hw' : v'.WeakWellFormed D Δ)
    (hcopied : OperandSafety.Copied v')
    (hnew : ∀ {Q ℓ P α₀ τ₀ α τ}, Read v' Q (.shrBorrow ℓ P α₀ τ₀ α τ) →
      ∃ (π_l π' : Path) (vis : Bool) (β : Option Lifetime) (vl va : Value),
        EnvRead Ω π_l (.shrLoan vis ℓ β vl) ∧
        PlaceEval Γ Ω (π_l ++ [PathElem.loan]) vl P .immut va π' ∧ CompatType D va τ₀) :
    (Env.consAnon v' Ω).WeakWellFormed D Δ Γ := by
  apply hs.cons_copied_of_present hw' hcopied
  intro Q ℓ P α₀ τ₀ α τ π_l vis β vl hb hl
  obtain ⟨ρ_l, π', vis', β', vl', va, hs_l, hp, ht⟩ := hnew hb
  have hpath := hs.loanUnique hs_l hl rfl rfl
  subst π_l
  have hvalue := hs_l.det hl
  cases hvalue
  exact ⟨π', _, hp, ht⟩

theorem Env.WeakWellFormed.copy {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {π : Path} {v v' : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π v) (hc : Copy D Δ Γ v v') :
    (Env.consAnon v' Ω).WeakWellFormed D Δ Γ := by
  have hw := hs.read hr
  apply hs.cons_copied_of_present (hc.weak_preserves_value hs.declsWf hw).1
    (OperandSafety.copied_of_copy hc)
  intro Q ℓ P α₀ τ₀ α τ π_l vis γ vl hb hl
  obtain ⟨R, β₀, σ₀, β, σ, hs_b, hcompat⟩ := hc.sharedBorrow_origin_compat hs.declsWf hw hb
  obtain ⟨π', va, hp, ht⟩ := hs.sbToSl (hr.append hs_b) hl
  exact ⟨π', va, hp, ht.trans hcompat⟩

theorem Env.WeakWellFormed.cons_shrBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value} {π_l π' : Path} {vis : Bool}
    {β : Option Lifetime} {vl va : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hv : (Value.shrBorrow ℓ P α₀ τ₀ α τ).WeakWellFormed D Δ)
    (hl : EnvRead Ω π_l (.shrLoan vis ℓ β vl))
    (hp : PlaceEval Γ Ω (π_l ++ [PathElem.loan]) vl P .immut va π')
    (ht : CompatType D va τ₀) :
    (Env.consAnon (.shrBorrow ℓ P α₀ τ₀ α τ) Ω).WeakWellFormed D Δ Γ := by
  apply hs.cons_copied hv (OperandSafety.copied_shrBorrow _ _ _ _ _ _)
  intro Q ℓ' P' α₀' τ₀' α' τ' hr
  have he := (OperandSafety.read_leaf_self (by intro e; simp [Value.childAt]) hr).2
  cases he
  exact ⟨π_l, π', vis, β, vl, va, hl, hp, ht⟩

theorem Env.WeakWellFormed.pack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {vs : List Value} {agg : Value}
    (hs : (Env.consAnonList vs.reverse Ω).WeakWellFormed D Δ Γ)
    (hw : agg.WeakWellFormed D Δ) (hloan : agg.loanId = none)
    (hborrow : agg.mutBorrowId = none)
    (hsb : ∀ ℓ P α₀ τ₀ α τ, agg ≠ .shrBorrow ℓ P α₀ τ₀ α τ)
    (hfields : ∀ i (hi : i < vs.length), Read agg [.field i] vs[i])
    (hback : ∀ {π u}, EnvRead (Env.consAnon agg Ω) π u → u ≠ agg →
      ∃ ρ, TupleStackCorr vs.length π ρ ∧ EnvRead (Env.consAnonList vs.reverse Ω) ρ u) :
    (Env.consAnon agg Ω).WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hw
    · exact hs.bindingsWf p (mem_consAnonList_of_mem hp)
  · intro π₀ π₁ ℓ u₀ u₁ hr₀ hr₁ hid₀ hid₁
    obtain ⟨ρ₀, hrel₀, hs₀⟩ := hback hr₀ (by intro he; subst u₀; rw [hloan] at hid₀; cases hid₀)
    obtain ⟨ρ₁, hrel₁, hs₁⟩ := hback hr₁ (by intro he; subst u₁; rw [hloan] at hid₁; cases hid₁)
    have he := hs.loanUnique hs₀ hs₁ hid₀ hid₁
    subst ρ₁
    exact tupleStackCorr_inj hrel₁ hrel₀
  · intro π₀ π₁ ℓ u₀ u₁ hr₀ hr₁ hid₀ hid₁
    obtain ⟨ρ₀, hrel₀, hs₀⟩ := hback hr₀ (by intro he; subst u₀; rw [hborrow] at hid₀; cases hid₀)
    obtain ⟨ρ₁, hrel₁, hs₁⟩ := hback hr₁ (by intro he; subst u₁; rw [hborrow] at hid₁; cases hid₁)
    have he := hs.borrowUnique hs₀ hs₁ hid₀ hid₁
    subst ρ₁
    exact tupleStackCorr_inj hrel₁ hrel₀
  · intro π_l vis ℓ α₀ α τ ts hl
    obtain ⟨ρ_l, hrel_l, hs_l⟩ := hback hl (by intro he; subst agg; simp [Value.loanId] at hloan)
    obtain ⟨ρ_b, β₀, β, tp, vc, hb, ht⟩ := hs.mlToMb hs_l
    obtain ⟨π_b, hrel_b, hb'⟩ := OperandPreservation.stack_read_pack_corr hfields hb
    exact ⟨π_b, β₀, β, tp, vc, hb', ht⟩
  · intro π_b ℓ β₀ β tp vc hb
    obtain ⟨ρ_b, hrel_b, hs_b⟩ := hback hb (by intro he; subst agg; simp [Value.mutBorrowId] at hborrow)
    obtain ⟨ρ_l, vis, α₀, α, τ, ts, hl, ht⟩ := hs.mbToMl hs_b
    obtain ⟨π_l, hrel_l, hl'⟩ := OperandPreservation.stack_read_pack_corr hfields hl
    exact ⟨π_l, vis, α₀, α, τ, ts, hl', ht⟩
  · intro π_l vis ℓ α τ ts hl
    obtain ⟨ρ_l, hrel_l, hs_l⟩ := hback hl (by intro he; subst agg; simp [Value.loanId] at hloan)
    obtain ⟨ρ_b, β, tp, tc, vc, hb, ht⟩ := hs.cmlToCmb hs_l
    obtain ⟨π_b, hrel_b, hb'⟩ := OperandPreservation.stack_read_pack_corr hfields hb
    exact ⟨π_b, β, tp, tc, vc, hb', ht⟩
  · intro π_b ℓ β tp tc vc hb
    obtain ⟨ρ_b, hrel_b, hs_b⟩ := hback hb (by intro he; subst agg; simp [Value.mutBorrowId] at hborrow)
    obtain ⟨ρ_l, vis, α, τ, ts, hl, ht⟩ := hs.cmbToCml hs_b
    obtain ⟨π_l, hrel_l, hl'⟩ := OperandPreservation.stack_read_pack_corr hfields hl
    exact ⟨π_l, vis, α, τ, ts, hl', ht⟩
  · intro π_b π_l ℓ P α₀ τ₀ α τ vis β vl hb hl
    obtain ⟨ρ_b, hrel_b, hs_b⟩ := hback hb (fun he => hsb _ _ _ _ _ _ he.symm)
    obtain ⟨ρ_l, hrel_l, hs_l⟩ := hback hl
      (by intro he; subst agg; simp [Value.loanId] at hloan)
    obtain ⟨ρ', va, hp, ht⟩ := hs.sbToSl hs_b hs_l
    obtain ⟨π', hrel', hp'⟩ := hp.map_relation
      (R := fun σs σt => TupleStackCorr vs.length σt σs)
      (fun h e => h.append e)
      (fun h => OperandPreservation.stack_read_pack_corr hfields h)
      (fun h => OperandPreservation.stack_read_pack_corr hfields h)
      (hrel_l.append .loan)
    exact ⟨π', va, hp', ht⟩

theorem Env.WeakWellFormed.recontextualize {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env} (hs : Ω.WeakWellFormed D Δ Γ)
    (hΔ : TyVarCtx.WellFormed D Δ Γ') : Ω.WeakWellFormed D Δ Γ' := by
  refine ⟨hs.declsWf, hΔ, hs.bindingsWf, hs.loanUnique, hs.borrowUnique,
    hs.mlToMb, hs.mbToMl, hs.cmlToCmb, hs.cmbToCml, ?_⟩
  intro π π_l ℓ P α₀ τ₀ α τ vis β vl hr hl
  obtain ⟨π', va, hp, ht⟩ := hs.sbToSl hr hl
  exact ⟨π', va, hp.immut_context rfl, ht⟩

end BorrowCheck.LLBCA

end
