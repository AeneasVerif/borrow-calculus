module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Values
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Place
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Preservation
public import BorrowCheck.LLBC.Proofs.Sim.Operand.RawRelocation
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelectedCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Assign.AssignReloc
import all BorrowCheck.LLBC.Proofs.Sim.Operand.Preservation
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
  | ifThenElse he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.1 hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hv.1) hc
      exact ⟨hchild', hv.2.1, replace_compatible hv.2.2.1 hcomp, hv.2.2.2⟩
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
  | cyclicMutBorrow he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.2.2.1 hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hv.2.2.1) hc
      exact ⟨hv.1, replace_compatible hv.2.1 hcomp, hchild', hv.2.2.2⟩
  | bot he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.2.1 hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hv.2.1) hc
      exact ⟨replace_compatible hv.1 hcomp, hchild', hv.2.2⟩
  | virtualMutLoan he hP hout hw ih | resLoan he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.1 hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hv.1) hc
      exact ⟨hchild', replace_compatible hv.2.1 hcomp, hv.2.2⟩
  | cyclicResLoan he hP hout hw ih =>
      subst he; subst hP; subst hout
      exact ⟨ih hv.1 hn (hr.after_child rfl) hc, hv.2⟩
  | activatedResBorrow he hP hout hw ih | activatedResLoan he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.2.1 hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hv.2.1) hc
      exact ⟨hv.1, hchild', replace_compatible hv.2.2 hcomp⟩
  | fieldTuple he hg hP hout hw ih =>
      subst he; subst hP; subst hout
      simp only [Value.WeakWellFormed] at hv ⊢
      exact hv.set (ih (hv.get hg) hn (hr.after_child (by simp [Value.childAt, hg])) hc)
  | @fieldAdt v new out vi vi' T tag cons αs ts vs ηs τ_h_0? i P Q he hg hP hout hw ih =>
      subst he; subst hP; subst hout
      obtain ⟨hheader, hvs, htype, hpinWf, hpinNone⟩ := hv
      have hchild := hvs.get hg
      have hread : Read vi Q old := hr.after_child (by simp [Value.childAt, hg])
      have hchild' := ih hchild hn hread hc
      have hcomp := OperandPreservation.write_toBC_compat hw hread
        (OperandPreservation.LayoutTree.of_weak hD hΔ hchild) hc
      obtain ⟨Td, hd, hshape, hα, ht, hindex, hfields⟩ := hheader
      refine ⟨⟨Td, hd, hshape, hα, ht, hindex, ?_⟩, hvs.set hchild', htype, hpinWf, hpinNone⟩
      dsimp only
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

/-- A write keeps `Value.StrongAdtHere` at the root: below the root, the root keeps its
    constructor, and an ADT root keeps its header, hidden list and pin. -/
theorem Value.StrongAdtHere.of_write {D : BC.DeclCtx} {a b x : Value} {Q : PathElems}
    (hw : Write a Q x b) (hx : x.StrongAdtHere D) (h : a.StrongAdtHere D) :
    b.StrongAdtHere D := by
  intro T n cons αs? τs vs ηs τ_h_0? hb
  cases hw with
  | base hp ho =>
      subst ho
      exact hx _ _ _ _ _ _ _ _ hb
  | fieldAdt hv hg hp ho =>
      subst hv ho
      cases hb
      obtain ⟨h₁, h₂, h₃⟩ := h _ _ _ _ _ _ _ _ rfl
      refine ⟨h₁, h₂, fun αs τ_h_0 hα hc hη hτ => ?_⟩
      subst hα hc
      simpa only [Value.toBC] using h₃ αs τ_h_0 rfl rfl hη hτ
  | ifThenElse hv hp ho | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho | bot hv hp ho
  | shrLoan hv hp ho | activatedResBorrow hv hp ho | activatedResLoan hv hp ho
  | resLoan hv hp ho | cyclicResLoan hv hp ho | fieldTuple hv hg hp ho =>
      subst ho
      cases hb

/-- Copies satisfy `Value.StrongAdt`: Copy-Adt produces the empty hidden list and no pin,
    and folds only constructors without existential lifetimes. -/
theorem Copy.strongAdt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v out : Value}
    (hcopy : Copy D Δ Γ v out) : out.StrongAdt D := by
  have hnotAdt : ∀ w : Value, (∀ T n c a t u ηs p, w ≠ .adt T n c a t u ηs p) →
      w.StrongAdtHere D :=
    fun w hw T n c a t u ηs p he => absurd he (hw T n c a t u ηs p)
  have hleaf : ∀ w : Value, (∀ T n c a t u ηs p, w ≠ .adt T n c a t u ηs p) →
      (∀ e, w.childAt e = none) → w.StrongAdt D :=
    fun w hw hl => Value.ReadProperty.of_children (hnotAdt w hw)
      (fun e c h => by rw [hl e] at h; cases h)
  induction hcopy with
  | var hv hout _ _ ih =>
      subst hv hout
      refine Value.ReadProperty.of_children
        (hnotAdt _ (fun _ _ _ _ _ _ _ _ he => by cases he)) ?_
      intro e c h
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact ih
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | lit hv hout | literalValue hv hout | shrBorrow hv hout | fnPtr hv hout
  | symbolicElim hv hout =>
      subst hout
      exact hleaf _ (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => match e with
          | .var | .deref | .loan | .cycle | .bot | .field _ | .ifThenElse => rfl)
  | tuple hv hout hlen _ ih =>
      subst hout
      refine Value.ReadProperty.of_children
        (hnotAdt _ (fun _ _ _ _ _ _ _ _ he => by cases he)) ?_
      intro e c h
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
          exact ih i (by omega)
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h
  | adt hv hout hlen _ _ hd _ _ _ hfold ih =>
      subst hout
      refine Value.ReadProperty.of_children ?_ ?_
      · intro T n c a t u ηs p he
        cases he
        refine ⟨fun h => (h rfl).elim, fun hc T_d hT hne => ?_,
          fun _ _ _ _ hne => (hne rfl).elim⟩
        obtain ⟨_, -, -, -, hex, -⟩ := hfold hc
        obtain rfl := hd.unique hT
        exact (hne hex).elim
      · intro e c h
        cases e with
        | field i =>
            simp only [Value.childAt] at h
            obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
            exact ih i (by omega)
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | activatedResBorrowSkip _ _ ih | activatedResLoanSkip _ _ ih | botSkip _ _ ih
  | ifThenElseSkip _ _ ih => exact ih
  | ifThenElse hv hout _ _ _ ih =>
      subst hout
      refine Value.ReadProperty.of_children
        (hnotAdt _ (fun _ _ _ _ _ _ _ _ he => by cases he)) ?_
      intro e c h
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact ih
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h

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

theorem EnvWrite.weak_move {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v : Value} {τ : BC.Value}
    (hs : LLBC.SimInv D Δ Γ Ω) (hp : Place Γ Ω p .mut v π)
    (hc : BC.Compat D v.toBC τ) (hw : EnvWrite Ω π (.bot none τ) Ω') :
    LLBC.SimInv D Δ Γ (Env.consAnon v Ω') := by
  have hv := hs.1.read hp.read_at_output
  have hbot : (Value.bot none τ).WeakWellFormed D Δ := hc.wf_fwd hs.1.declsWf hv.toBCWF
  have hcomp : BC.Compat D v.toBC (Value.bot none τ).toBC := by
    simp only [Value.toBC]
    exact hc.trans (BC.Compat.bot rfl (.refl rfl)).symm
  have hb := hw.weak_bindings hs.1.declsWf hs.1.tyVarsWf hs.1.bindingsWf
    hbot hp.read_at_output hcomp
  have hb' : ∀ p ∈ (Env.consAnon v Ω').bindings, p.2.WeakWellFormed D Δ := by
    intro p he
    simp only [Env.bindings_consAnon, List.mem_cons] at he
    rcases he with rfl | he
    · exact hv
    · exact hb p he
  constructor
  · refine ⟨hs.1.declsWf, hs.1.tyVarsWf, hb', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro π u hu
      by_cases hbot : u = .bot none τ
      · subst hbot
        intro _ _ _ _ _ _ _ _ he
        cases he
      · obtain ⟨source, before, -, hread, he | ⟨Q, hwrite⟩⟩ :=
          OperandPreservation.relocated_read_origin hp.read_at_output hw hu hbot
        · subst he
          exact hs.1.strongAdt hread
        · exact Value.StrongAdtHere.of_write hwrite
            (fun _ _ _ _ _ _ _ _ he => by cases he) (hs.1.strongAdt hread)
    · intro π₀ π₁ ℓ r₀ r₁ hr₀ hr₁ hid₀ hid₁
      obtain ⟨ρ₀, u₀, hrel₀, hs₀, hi₀⟩ :=
        RawRelocation.backward (K := fun u => u.loanId = some ℓ) hp.read_at_output hw hr₀ hid₀
          (by simp [Value.loanId]) OperandSafety.write_loan_origin
      obtain ⟨ρ₁, u₁, hrel₁, hs₁, hi₁⟩ :=
        RawRelocation.backward (K := fun u => u.loanId = some ℓ) hp.read_at_output hw hr₁ hid₁
          (by simp [Value.loanId]) OperandSafety.write_loan_origin
      have he := hs.1.loanUnique hs₀ hs₁ hi₀ hi₁
      subst ρ₁
      apply (OperandPreservation.relocated_read_injective hw hrel₀ hrel₁ hr₀ hr₁ ?_ ?_).symm
      · intro he; subst r₀; simp [Value.loanId] at hid₀
      · intro he; subst r₁; simp [Value.loanId] at hid₁
    · intro π₀ π₁ ℓ r₀ r₁ hr₀ hr₁ hid₀ hid₁
      obtain ⟨ρ₀, u₀, hrel₀, hs₀, hi₀⟩ :=
        RawRelocation.backward (K := fun u => u.mutBorrowId = some ℓ) hp.read_at_output hw hr₀ hid₀
          (by simp [Value.mutBorrowId]) RawRelocation.write_borrowId
      obtain ⟨ρ₁, u₁, hrel₁, hs₁, hi₁⟩ :=
        RawRelocation.backward (K := fun u => u.mutBorrowId = some ℓ) hp.read_at_output hw hr₁ hid₁
          (by simp [Value.mutBorrowId]) RawRelocation.write_borrowId
      have he := hs.1.borrowUnique hs₀ hs₁ hi₀ hi₁
      subst ρ₁
      apply (OperandPreservation.relocated_read_injective hw hrel₀ hrel₁ hr₀ hr₁ ?_ ?_).symm
      · intro he; subst r₀; simp [Value.mutBorrowId] at hid₀
      · intro he; subst r₁; simp [Value.mutBorrowId] at hid₁
    · intro π_l vis ℓ α₀ α tf ts hl
      obtain ⟨ρ_l, before, hrel, hsource, he⟩ :=
        RawRelocation.backward (K := fun u => u = .mutLoan vis ℓ α₀ α tf ts)
          hp.read_at_output hw hl rfl (by intro he; cases he)
          (fun hwrite he => (RawRelocation.write_mutLoan_backward hwrite he).elim)
      subst before
      obtain ⟨ρ_b, β₀, β, tp₀, tp, vc, hs_b, ht⟩ := hs.1.mlToMb hsource
      obtain ⟨π_b, u, hb, vc', he⟩ :=
        RawRelocation.forward (K := fun u => ∃ c, u = .mutBorrow ℓ β₀ β tp₀ tp c)
          hp.read_at_output hw hs_b ⟨vc, rfl⟩ RawRelocation.write_mutBorrow_forward
      subst u
      exact ⟨π_b, β₀, β, tp₀, tp, vc', hb, ht⟩
    · intro π_b ℓ β₀ β tp₀ tp vc hb
      obtain ⟨ρ_b, before, hrel, hsource, vc₀, he⟩ :=
        RawRelocation.backward (K := fun u => ∃ c, u = .mutBorrow ℓ β₀ β tp₀ tp c)
          hp.read_at_output hw hb ⟨vc, rfl⟩ (by rintro ⟨c, he⟩; cases he)
          RawRelocation.write_mutBorrow_backward
      subst before
      obtain ⟨ρ_l, vis, α₀, α, tf, ts, hs_l, ht⟩ := hs.1.mbToMl hsource
      obtain ⟨π_l, hl⟩ := RawRelocation.mutLoan_forward hp.read_at_output hw hs_l
      exact ⟨π_l, vis, α₀, α, tf, ts, hl, ht⟩
    · intro π_l vis ℓ Α_c α tf ts hl
      obtain ⟨ρ_l, before, hrel, hsource, he⟩ :=
        RawRelocation.backward (K := fun u => u = .cyclicMutLoan vis ℓ Α_c α tf ts)
          hp.read_at_output hw hl rfl (by intro he; cases he)
          (fun hwrite he => (RawRelocation.write_cyclicMutLoan_backward hwrite he).elim)
      subst before
      obtain ⟨ρ_b, β, tp₀, tp, tc₀, tc, vc, hs_b, ht⟩ := hs.1.cmlToCmb hsource
      obtain ⟨π_b, u, hb, vc', he⟩ :=
        RawRelocation.forward (K := fun u => ∃ c, u = .cyclicMutBorrow ℓ Α_c β tp₀ tp tc₀ tc c)
          hp.read_at_output hw hs_b ⟨vc, rfl⟩ RawRelocation.write_cyclicMutBorrow_forward
      subst u
      have hbefore := hs.1.read hs_b
      have hafter := hb.weak_value hb'
      exact ⟨π_b, β, tp₀, tp, tc₀, tc, vc', hb, hafter.2.1.trans (hbefore.2.1.symm.trans ht)⟩
    · intro π_b ℓ Α_c β tp₀ tp tc₀ tc vc hb
      obtain ⟨ρ_b, before, hrel, hsource, vc₀, he⟩ :=
        RawRelocation.backward (K := fun u => ∃ c, u = .cyclicMutBorrow ℓ Α_c β tp₀ tp tc₀ tc c)
          hp.read_at_output hw hb ⟨vc, rfl⟩ (by rintro ⟨c, he⟩; cases he)
          RawRelocation.write_cyclicMutBorrow_backward
      subst before
      obtain ⟨ρ_l, vis, α, tf, ts, hs_l, ht⟩ := hs.1.cmbToCml hsource
      obtain ⟨π_l, hl⟩ := RawRelocation.cyclicMutLoan_forward hp.read_at_output hw hs_l
      have hbefore := hs.1.read hsource
      have hafter := hb.weak_value hb'
      exact ⟨π_l, vis, α, tf, ts, hl, hafter.2.1.trans (hbefore.2.1.symm.trans ht)⟩
    · intro π_l π_b res res_b vis ℓ α_l₀ α_b₀ α_b β_l₀ β_b₀ α_l β_b β_l
        p_l p_b f_l f_b_0 f_b ts_l ts_b vc hl hb
      obtain ⟨ρ_l, before_l, hrel_l, hl₀, c₀, he_l⟩ :=
        RawRelocation.backward
          (K := fun u => ∃ c, u = .resLoan res ℓ α_l₀ α_l p_l c vis β_l₀ β_l f_l ts_l)
          hp.read_at_output hw hl ⟨vc, rfl⟩ (by rintro ⟨c, he⟩; cases he)
          RawRelocation.write_resLoan_backward
      obtain ⟨ρ_b, before_b, hrel_b, hb₀, he_b⟩ :=
        RawRelocation.backward
          (K := fun u => u = .resBorrow res_b ℓ α_b₀ α_b p_b ts_b β_b₀ β_b f_b_0 f_b)
          hp.read_at_output hw hb rfl (by intro he; cases he)
          (fun hwrite he => (RawRelocation.write_resBorrow_backward hwrite he).elim)
      subst before_l; subst before_b
      exact hs.1.rlRbCompat hl₀ hb₀
    · intro π_l π_b vis ℓ Α_c β_l₀ β_b₀ β_l β_b f_l f_b_0 f_b p ts_l ts_b vc hl hb
      obtain ⟨ρ_l, before_l, hrel_l, hl₀, c₀, he_l⟩ :=
        RawRelocation.backward
          (K := fun u => ∃ c, u = .cyclicResLoan vis ℓ Α_c β_l₀ β_l f_l ts_l c)
          hp.read_at_output hw hl ⟨vc, rfl⟩ (by rintro ⟨c, he⟩; cases he)
          RawRelocation.write_cyclicResLoan_backward
      obtain ⟨ρ_b, before_b, hrel_b, hb₀, he_b⟩ :=
        RawRelocation.backward
          (K := fun u => u = .cyclicResBorrow ℓ Α_c β_b₀ β_b f_b_0 f_b p ts_b)
          hp.read_at_output hw hb rfl (by intro he; cases he)
          (fun hwrite he => (RawRelocation.write_cyclicResBorrow_backward hwrite he).elim)
      subst before_l; subst before_b
      exact hs.1.crlCrbCompat hl₀ hb₀
  · exact Env.ClosedCycles.move_operand hs.2 hp hw

theorem Copy.sharedBorrow_origin_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    ∀ {Q ℓ α₀ τ₀ α τ}, Read v' Q (.shrBorrow ℓ α₀ τ₀ α τ) →
      ∃ R β₀ σ₀ β σ, Read v R (.shrBorrow ℓ β₀ σ₀ β σ) ∧ BC.Compat D σ₀ τ₀ := by
  induction h with
  | lit hv hv' | literalValue hv hv' | fnPtr hv hv' =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv'
      have he := (OperandSafety.read_leaf_self (by intro e; simp [Value.childAt]) hr).2
      cases he
  | symbolicElim hv hv' hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv; subst hv'
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih (by trivial) hr
      have he := (OperandSafety.read_leaf_self (by intro e; simp [Value.childAt]) hb).2
      cases he
  | ifThenElseSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw.1 hr
      exact ⟨.ifThenElse :: R, β₀, σ₀, β, σ, .ifThenElse rfl rfl hb, ht⟩
  | ifThenElse hv hv' hc hcompat hvalid ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv; subst hv'
      obtain ⟨Q', rfl, hread⟩ := hr.ifThenElse_payload (by intro he; cases he)
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw.1 hread
      exact ⟨.ifThenElse :: R, β₀, σ₀, β, σ, .ifThenElse rfl rfl hb, ht⟩
  | var hv hv' hcopy hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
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
          | ifThenElse => simp [Value.childAt] at hg
  | @shrBorrow v v' ℓ α₀ β α τ₀ τ τ' hv hv' hsub hle =>
      intro Q ℓ₁ α₁ τ₁ β₁ σ₁ hr
      subst hv; subst hv'
      have he := (OperandSafety.read_leaf_self (by intro e; simp [Value.childAt]) hr).2
      injection he with hℓ ha ht hb hs
      subst ℓ₁; subst α₁; subst τ₁; subst β₁; subst σ₁
      exact ⟨[], α₀, τ₀, α, τ, .base rfl rfl, hsub.toCompatRec hD hw.2.1.toL⟩
  | @tuple v v' vs vs' hv hv' hlen hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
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
          | ifThenElse => simp [Value.childAt] at hg
  | @adt v v' T T_d n cons cons' αs? αs'? τs τs' vs vs' _ _ hv hv' hlen hc _ _ _ _ _ _ ih =>
      intro Q ℓ α₀ τ₀ α τ hr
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
                ih i hiv (Values.WeakWellFormed.get hw.2.1 (List.getElem?_eq_getElem hiv)) hu
              exact ⟨.field i :: R, β₀, σ₀, β, σ,
                .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl hb, ht⟩
          | deref => simp [Value.childAt] at hg
          | loan => simp [Value.childAt] at hg
          | bot => simp [Value.childAt] at hg
          | var => simp [Value.childAt] at hg
          | cycle => simp [Value.childAt] at hg
          | ifThenElse => simp [Value.childAt] at hg
  | shrLoan hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .shrLoan rfl rfl hb, ht⟩
  | virtualMutLoanSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw.1 hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .virtualMutLoan rfl rfl hb, ht⟩
  | fakeMutLoanSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .fakeMutLoan rfl rfl hb, ht⟩
  | activatedResBorrowSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw.2.1 hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .activatedResBorrow rfl rfl hb, ht⟩
  | activatedResLoanSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb, ht⟩ := ih hw.2.1 hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .activatedResLoan rfl rfl hb, ht⟩
  | botSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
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

private theorem Env.WeakWellFormed.cons_ownerFree
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v' : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hw' : v'.WeakWellFormed D Δ) (hsa : v'.StrongAdt D)
    (hloan : ∀ {P w}, Read v' P w → w.loanId = none)
    (hborrow : ∀ {P w}, Read v' P w → w.mutBorrowId = none) :
    (Env.consAnon v' Ω).WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hw'
    · exact hs.bindingsWf p hp
  · intro π u hu
    obtain ⟨i, P⟩ := π
    cases i with
    | zero =>
        have h := hsa
        rw [Value.StrongAdt, Value.ReadProperty] at h
        exact h (consAnon_envRead_zero.mp hu)
    | succ i => exact hs.strongAdt (consAnon_envRead_succ.mp hu)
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
    obtain ⟨ρ_b, β₀, β, tp₀, tp, vc, hb, ht⟩ := hs.mlToMb hs_l
    exact ⟨shiftPath ρ_b, β₀, β, tp₀, tp, vc, read_added hb, ht⟩
  · intro π_b ℓ β₀ β tp₀ tp vc hb
    obtain ⟨ρ_b, he, hs_b⟩ := read_added_noId Value.mutBorrowId hborrow rfl hb
    obtain ⟨ρ_l, vis, α₀, α, τ, ts, hl, ht⟩ := hs.mbToMl hs_b
    exact ⟨shiftPath ρ_l, vis, α₀, α, τ, ts, read_added hl, ht⟩
  · intro π_l vis ℓ Α_c α τ ts hl
    obtain ⟨ρ_l, he, hs_l⟩ := read_added_noId Value.loanId hloan rfl hl
    obtain ⟨ρ_b, β, tp₀, tp, tc₀, tc, vc, hb, ht⟩ := hs.cmlToCmb hs_l
    exact ⟨shiftPath ρ_b, β, tp₀, tp, tc₀, tc, vc, read_added hb, ht⟩
  · intro π_b ℓ Α_c β tp₀ tp tc₀ tc vc hb
    obtain ⟨ρ_b, he, hs_b⟩ := read_added_noId Value.mutBorrowId hborrow rfl hb
    obtain ⟨ρ_l, vis, α, τ, ts, hl, ht⟩ := hs.cmbToCml hs_b
    exact ⟨shiftPath ρ_l, vis, α, τ, ts, read_added hl, ht⟩

  · intros; rename_i hl hb
    obtain ⟨ρ_l, he_l, hl₀⟩ := read_added_noId Value.loanId hloan rfl hl
    obtain ⟨ρ_b, he_b, hb₀⟩ := read_added_noId Value.mutBorrowId hborrow rfl hb
    exact hs.rlRbCompat hl₀ hb₀
  · intros; rename_i hl hb
    obtain ⟨ρ_l, he_l, hl₀⟩ := read_added_noId Value.loanId hloan rfl hl
    obtain ⟨ρ_b, he_b, hb₀⟩ := read_added_noId Value.mutBorrowId hborrow rfl hb
    exact hs.crlCrbCompat hl₀ hb₀

theorem Env.WeakWellFormed.cons_copied
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v' : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hw' : v'.WeakWellFormed D Δ) (hsa : v'.StrongAdt D)
    (hcopied : OperandSafety.Copied v') :
    (Env.consAnon v' Ω).WeakWellFormed D Δ Γ :=
  hs.cons_ownerFree hw' hsa (fun h => (hcopied.read h).loanId)
    (fun h => (hcopied.read h).mutBorrowId)

theorem Env.WeakWellFormed.copy {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {π : Path} {v v' : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π v) (hc : Copy D Δ Γ v v') :
    (Env.consAnon v' Ω).WeakWellFormed D Δ Γ := by
  have hw := hs.read hr
  have howners : ∀ {P u}, Read v' P u → u.loanId = none ∧ u.mutBorrowId = none :=
    (OperandPreservation.copy_runtime_guards hc).2
  exact hs.cons_ownerFree (hc.weak_preserves_value hs.declsWf hw).1 hc.strongAdt
    (fun h => (howners h).1) (fun h => (howners h).2)

theorem Env.WeakWellFormed.cons_shrBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hv : (Value.shrBorrow ℓ α₀ τ₀ α τ).WeakWellFormed D Δ) :
    (Env.consAnon (.shrBorrow ℓ α₀ τ₀ α τ) Ω).WeakWellFormed D Δ Γ := by
  have hsa : (Value.shrBorrow ℓ α₀ τ₀ α τ).StrongAdt D :=
    Value.ReadProperty.of_children (fun _ _ _ _ _ _ _ _ he => by cases he)
      (fun e c h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.childAt] at h)
  exact hs.cons_copied hv hsa (OperandSafety.copied_shrBorrow _ _ _ _ _)

theorem Env.WeakWellFormed.pack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {vs : List Value} {agg : Value}
    (hs : (Env.consAnonList vs.reverse Ω).WeakWellFormed D Δ Γ)
    (hw : agg.WeakWellFormed D Δ) (hsa : agg.StrongAdtHere D) (hloan : agg.loanId = none)
    (hborrow : agg.mutBorrowId = none)
    (hfields : ∀ i (hi : i < vs.length), Read agg [.field i] vs[i])
    (hback : ∀ {π u}, EnvRead (Env.consAnon agg Ω) π u → u ≠ agg →
      ∃ ρ, TupleStackCorr vs.length π ρ ∧ EnvRead (Env.consAnonList vs.reverse Ω) ρ u) :
    (Env.consAnon agg Ω).WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hw
    · exact hs.bindingsWf p (mem_consAnonList_of_mem hp)
  · intro π u hu
    by_cases hroot : u = agg
    · subst hroot
      exact hsa
    · obtain ⟨ρ, -, hρ⟩ := hback hu hroot
      exact hs.strongAdt hρ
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
    obtain ⟨ρ_b, β₀, β, tp₀, tp, vc, hb, ht⟩ := hs.mlToMb hs_l
    obtain ⟨π_b, hrel_b, hb'⟩ := OperandPreservation.stack_read_pack_corr hfields hb
    exact ⟨π_b, β₀, β, tp₀, tp, vc, hb', ht⟩
  · intro π_b ℓ β₀ β tp₀ tp vc hb
    obtain ⟨ρ_b, hrel_b, hs_b⟩ := hback hb (by intro he; subst agg; simp [Value.mutBorrowId] at hborrow)
    obtain ⟨ρ_l, vis, α₀, α, τ, ts, hl, ht⟩ := hs.mbToMl hs_b
    obtain ⟨π_l, hrel_l, hl'⟩ := OperandPreservation.stack_read_pack_corr hfields hl
    exact ⟨π_l, vis, α₀, α, τ, ts, hl', ht⟩
  · intro π_l vis ℓ Α_c α τ ts hl
    obtain ⟨ρ_l, hrel_l, hs_l⟩ := hback hl (by intro he; subst agg; simp [Value.loanId] at hloan)
    obtain ⟨ρ_b, β, tp₀, tp, tc₀, tc, vc, hb, ht⟩ := hs.cmlToCmb hs_l
    obtain ⟨π_b, hrel_b, hb'⟩ := OperandPreservation.stack_read_pack_corr hfields hb
    exact ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb', ht⟩
  · intro π_b ℓ Α_c β tp₀ tp tc₀ tc vc hb
    obtain ⟨ρ_b, hrel_b, hs_b⟩ := hback hb (by intro he; subst agg; simp [Value.mutBorrowId] at hborrow)
    obtain ⟨ρ_l, vis, α, τ, ts, hl, ht⟩ := hs.cmbToCml hs_b
    obtain ⟨π_l, hrel_l, hl'⟩ := OperandPreservation.stack_read_pack_corr hfields hl
    exact ⟨π_l, vis, α, τ, ts, hl', ht⟩

  · intros; rename_i hl hb
    obtain ⟨ρ_l, hrel_l, hl₀⟩ := hback hl
      (by intro he; subst agg; simp [Value.loanId] at hloan)
    obtain ⟨ρ_b, hrel_b, hb₀⟩ := hback hb
      (by intro he; subst agg; simp [Value.mutBorrowId] at hborrow)
    exact hs.rlRbCompat hl₀ hb₀
  · intros; rename_i hl hb
    obtain ⟨ρ_l, hrel_l, hl₀⟩ := hback hl
      (by intro he; subst agg; simp [Value.loanId] at hloan)
    obtain ⟨ρ_b, hrel_b, hb₀⟩ := hback hb
      (by intro he; subst agg; simp [Value.mutBorrowId] at hborrow)
    exact hs.crlCrbCompat hl₀ hb₀

theorem Env.WeakWellFormed.recontextualize {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env} (hs : Ω.WeakWellFormed D Δ Γ)
    (hΔ : TyVarCtx.WellFormed D Δ Γ') : Ω.WeakWellFormed D Δ Γ' := by
  exact ⟨hs.declsWf, hΔ, hs.bindingsWf, hs.strongAdt, hs.loanUnique, hs.borrowUnique,
    hs.mlToMb, hs.mbToMl, hs.cmlToCmb, hs.cmbToCml, hs.rlRbCompat, hs.crlCrbCompat⟩

end BorrowCheck.LLBCA

end
