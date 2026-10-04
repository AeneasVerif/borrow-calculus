module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditional
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ClosedPayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditional
import all BorrowCheck.LLBCA.Proofs.Tests.SymbolicSimulationReorgCounterexamples

@[expose] public section

namespace BorrowCheck.LLBCA

open private Env.bindings_substLifetimes
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
open private reflectedFlag_read reflectedFlagBorrow reflectedFlagLoan reflectedFlagPayload
  reflectedFlagEnv conditional_leaf_path
  from BorrowCheck.LLBCA.Proofs.Tests.SymbolicSimulationReorgCounterexamples
open private conditional_leaf_read
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditional

private def sealedPayload (b : Bool) : Value :=
  .shrLoan true ⟨0⟩ (some ⟨"a"⟩)
    (.ifThenElse ⟨0⟩ b (.symbolic ⟨1⟩ ⟨true, .bool b⟩)
      (.symbolic ⟨1⟩ (.val (.bool b))))

private def sealedSafe (b : Bool) : Value → Prop
  | .lit _ | .symbolic .. | .ifThenElse .. => False
  | .var _ v => v = sealedPayload b
  | .tuple vs | .adt _ _ _ _ _ vs => ∀ v ∈ vs, sealedSafe b v
  | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. => True
  | .mutBorrow _ _ _ _ v | .cyclicMutBorrow _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .box v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResBorrow _ _ _ _ v | .activatedResLoan _ _ _ _ _ v
  | .cyclicResLoan _ _ _ _ _ _ v => sealedSafe b v
  | .deadMutBorrow _ _ _ v | .deadShrBorrow _ _ v | .bot v _ =>
      ∀ w ∈ v, sealedSafe b w

private theorem sealedSafe_subtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {v w : Value} {b : Bool}
    (hs : Subtype D Δ Γ Α Λ S v w) (h : sealedSafe b v) : sealedSafe b w := by
  apply Subtype.rec (t := hs)
    (motive_1 := fun _ _ v w _ => sealedSafe b v → sealedSafe b w)
    (motive_2 := fun _ _ _ _ => True)
  case refl => intros; subst_vars; assumption
  case transRule =>
    intro Α Λ v w mid hs ht ihs iht hv
    exact iht (ihs hv)
  case literalValue | symbolicElim | symbolicSubtype | ifThenElse | ifThenElseElim =>
    intros
    subst_vars
    simp only [sealedSafe] at *
  case mutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | box
    | activatedResBorrow | activatedResLoan | activatedResBorrowLeft
    | activatedResLoanLeft | resLoan =>
    intros
    subst_vars
    simp_all only [sealedSafe]
  case cyclicMutBorrow | deadMutBorrow | deadShrBorrow =>
    intros
    subst_vars
    simp_all only [sealedSafe, implies_true]
  case shrBorrow | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow =>
    intros
    subst_vars
    simp_all only [sealedSafe]
  case cyclicResLoan | activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    simp_all only [sealedSafe]
  case fakeMutLoanDeadLeft | shrLoanDeadLeft =>
    intros
    subst_vars
    simp_all only [sealedSafe]
  case virtualMutLoanDeadLeft =>
    intro Α Λ v w vi α₀ α τ_f τs vl hs hd hlen hstart hlast hsub hto ih hv
    subst v
    simp only [sealedSafe] at hv
    have hall : ∀ i (hi : i < vl.length), sealedSafe b vl[i] := by
      intro i
      induction i with
      | zero =>
          intro hi
          simpa only [hstart] using hv
      | succ i ihi =>
          intro hi
          have hb : i < (τ_f :: τs).length := by omega
          exact ih i hb (ihi (by omega))
    simpa only [hlast] using hall (τ_f :: τs).length (by omega)
  case tuple | adt =>
    intros
    subst_vars
    rename_i hlen hfields ih hv
    simp only [sealedSafe] at hv ⊢
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ih i (by omega) (hv _ (List.getElem_mem (by omega)))
  case bot =>
    intros
    subst_vars
    simp only [sealedSafe]
    intro w hw
    cases hw
    solve_by_elim
  case botBotEmpty => intros; subst_vars; simp only [sealedSafe, Option.mem_def, reduceCtorEq, false_implies, implies_true]
  case botBotValue =>
    intros
    subst_vars
    rename_i ih ihforget hv
    simp only [sealedSafe] at hv ⊢
    intro w hw
    cases hw
    exact ih (hv _ rfl)
  case mutBorrowDeadRight | shrBorrowDeadRight =>
    intros
    subst_vars
    rename_i hv
    simp only [sealedSafe]
    intro w hw
    cases hw
    exact hv
  case virtualMutLoanRight | fakeMutLoanRight | shrLoanRight =>
    intros
    subst_vars
    simp_all only [sealedSafe]
  case lit | var | mutBorrow | deadMutBorrow | cyclicMutLoan | mutLoan
    | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | shrLoan
    | deadShrBorrow | resBorrow | cyclicResBorrow | activatedResBorrow
    | resLoan | cyclicResLoan | activatedResLoan | box | tuple | bot | adt
    | symbolic | ifThenElse =>
    intros
    trivial
  exact h

private def sealedEnv (b : Bool) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, sealedSafe b p.2

private theorem sealed_read {v w : Value} {P : PathElems} {b : Bool}
    (h : sealedSafe b v) (hr : Read v P w) (hn : PathElem.var ∉ P) :
    sealedSafe b w := by
  induction hr with
  | base hp he => subst_vars; exact h
  | var hv hp hi ih =>
      subst_vars
      simp at hn
  | ifThenElse hv hp hi ih =>
      subst_vars
      simp only [sealedSafe] at h
  | derefBox hv hp hi ih | derefMutBorrow hv hp hi ih
  | cyclicMutBorrow hv hp hi ih | virtualMutLoan hv hp hi ih
  | fakeMutLoan hv hp hi ih | shrLoan hv hp hi ih | resLoan hv hp hi ih
  | activatedResLoan hv hp hi ih | activatedResBorrow hv hp hi ih
  | cyclicResLoan hv hp hi ih =>
      subst_vars
      simp only [sealedSafe] at h
      exact ih h (fun hm => hn (List.mem_cons_of_mem _ hm))
  | deadMutBorrow hv hp hi ih | deadShrBorrow hv hp hi ih | bot hv hp hi ih =>
      subst_vars
      simp only [sealedSafe] at h
      exact ih (h _ rfl) (fun hm => hn (List.mem_cons_of_mem _ hm))
  | fieldTuple hv hg hp hi ih | fieldAdt hv hg hp hi ih =>
      subst_vars
      simp only [sealedSafe] at h
      exact ih (h _ (List.mem_of_getElem? hg)) (fun hm => hn (List.mem_cons_of_mem _ hm))

private theorem sealed_envRead {Ω : Env} {π : Path} {v : Value} {b : Bool}
    (h : sealedEnv b Ω) (hr : EnvRead Ω π v) (hn : PathElem.var ∉ π.projs) :
    sealedSafe b v := by
  cases hr with
  | base hl hi =>
      obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
      exact sealed_read (h _ hm) hi hn

private theorem sealed_payload_read {b : Bool} {P : PathElems} {v : Value}
    (hr : Read (sealedPayload b) P v) :
    v = sealedPayload b ∨
      v = .ifThenElse ⟨0⟩ b (.symbolic ⟨1⟩ ⟨true, .bool b⟩)
        (.symbolic ⟨1⟩ (.val (.bool b))) ∨
      v = .symbolic ⟨1⟩ ⟨true, .bool b⟩ := by
  cases hr with
  | base hp he => exact .inl he
  | shrLoan hv hp hi =>
      cases hv
      cases hi with
      | base hp he => exact .inr (.inl he)
      | ifThenElse hv hp hi =>
          cases hv
          cases hi with
          | base hp he => exact .inr (.inr he)
          | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv
          | deadShrBorrow hv | cyclicMutBorrow hv | virtualMutLoan hv
          | fakeMutLoan hv | shrLoan hv | bot hv | resLoan hv | activatedResLoan hv
          | activatedResBorrow hv | cyclicResLoan hv | fieldTuple hv | fieldAdt hv
          | ifThenElse hv => cases hv
      | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | bot hv | resLoan hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | fieldTuple hv | fieldAdt hv => cases hv
  | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv
  | deadShrBorrow hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
  | bot hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | fieldTuple hv | fieldAdt hv | ifThenElse hv => cases hv

private theorem sealed_read_cases {v w : Value} {P : PathElems} {b : Bool}
    (h : sealedSafe b v) (hr : Read v P w) :
    sealedSafe b w ∨ ∃ Q, Read (sealedPayload b) Q w := by
  induction hr with
  | base hp he => subst_vars; exact .inl h
  | var hv hp hi ih =>
      subst_vars
      simp only [sealedSafe] at h
      subst h
      exact .inr ⟨_, hi⟩
  | ifThenElse hv hp hi ih =>
      subst_vars
      simp only [sealedSafe] at h
  | derefBox hv hp hi ih | derefMutBorrow hv hp hi ih
  | cyclicMutBorrow hv hp hi ih | virtualMutLoan hv hp hi ih
  | fakeMutLoan hv hp hi ih | shrLoan hv hp hi ih | resLoan hv hp hi ih
  | activatedResLoan hv hp hi ih | activatedResBorrow hv hp hi ih
  | cyclicResLoan hv hp hi ih =>
      subst_vars
      simp only [sealedSafe] at h
      exact ih h
  | deadMutBorrow hv hp hi ih | deadShrBorrow hv hp hi ih | bot hv hp hi ih =>
      subst_vars
      simp only [sealedSafe] at h
      exact ih (h _ rfl)
  | fieldTuple hv hg hp hi ih | fieldAdt hv hg hp hi ih =>
      subst_vars
      simp only [sealedSafe] at h
      exact ih (h _ (List.mem_of_getElem? hg))

private theorem sealed_envRead_cases {Ω : Env} {π : Path} {v : Value} {b : Bool}
    (h : sealedEnv b Ω) (hr : EnvRead Ω π v) :
    sealedSafe b v ∨ ∃ Q, Read (sealedPayload b) Q v := by
  cases hr with
  | base hl hi =>
      obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
      exact sealed_read_cases (h _ hm) hi

private theorem sealed_no_var {Ω : Env} {π : Path} {v : Value} {b : Bool}
    (h : sealedEnv b Ω) (hr : EnvRead Ω π v)
    (hne : ∀ Q, ¬ Read (sealedPayload b) Q v) : PathElem.var ∉ π.projs := by
  intro hm
  obtain ⟨ρ, name, payload, Q, hv, hi⟩ := hr.var_ancestor hm
  rcases sealed_envRead_cases h hv with hs | ⟨R, hR⟩
  · simp only [sealedSafe] at hs
    subst payload
    exact hne Q hi
  · rcases sealed_payload_read hR with he | he | he
    · cases he
    · cases he
    · cases he

private theorem sealed_all_set {α : Type} {P : α → Prop} {xs : List α}
    (h : ∀ x ∈ xs, P x) {new : α} (hn : P new) (i : Nat) :
    ∀ x ∈ xs.set i new, P x := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.set_cons_zero, List.mem_cons, forall_eq_or_imp]
          exact ⟨hn, fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
      | succ i =>
          simp only [List.set_cons_succ, List.mem_cons, forall_eq_or_imp]
          exact ⟨h _ (List.mem_cons_self ..),
            ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) i⟩

private theorem sealed_write {v w new : Value} {P : PathElems} {b : Bool}
    (hw : Write v P new w) (h : sealedSafe b v) (hn : PathElem.var ∉ P)
    (hnew : sealedSafe b new) : sealedSafe b w := by
  induction hw with
  | base hp he => subst_vars; exact hnew
  | var hv hp he hi ih =>
      subst_vars
      simp at hn
  | ifThenElse hv hp he hi ih =>
      subst_vars
      simp only [sealedSafe] at h
  | derefBox hv hp he hi ih | derefMutBorrow hv hp he hi ih
  | cyclicMutBorrow hv hp he hi ih | virtualMutLoan hv hp he hi ih
  | fakeMutLoan hv hp he hi ih | shrLoan hv hp he hi ih | resLoan hv hp he hi ih
  | activatedResLoan hv hp he hi ih | activatedResBorrow hv hp he hi ih
  | cyclicResLoan hv hp he hi ih =>
      subst_vars
      simp only [sealedSafe] at h ⊢
      exact ih h (fun hm => hn (List.mem_cons_of_mem _ hm)) hnew
  | deadMutBorrow hv hp he hi ih | deadShrBorrow hv hp he hi ih | bot hv hp he hi ih =>
      subst_vars
      simp only [sealedSafe] at h ⊢
      intro w hw
      cases hw
      exact ih (h _ rfl) (fun hm => hn (List.mem_cons_of_mem _ hm)) hnew
  | fieldTuple hv hg hp he hi ih | fieldAdt hv hg hp he hi ih =>
      subst_vars
      simp only [sealedSafe] at h ⊢
      exact sealed_all_set h
        (ih (h _ (List.mem_of_getElem? hg)) (fun hm => hn (List.mem_cons_of_mem _ hm)) hnew) _

private theorem sealed_envWrite {Ω Ω' : Env} {π : Path} {new : Value} {b : Bool}
    (hw : EnvWrite Ω π new Ω') (h : sealedEnv b Ω)
    (hn : PathElem.var ∉ π.projs) (hnew : sealedSafe b new) : sealedEnv b Ω' := by
  cases hw with
  | base hl hi he =>
      subst Ω'
      obtain ⟨⟨binder, old⟩, hg, he⟩ := Option.map_eq_some_iff.mp hl
      cases he
      have hs := sealed_write hi (h _ (List.mem_of_getElem? hg)) hn hnew
      unfold sealedEnv
      rw [Env.bindings_update _ _ _ hg]
      exact sealed_all_set h hs _

private theorem sealed_outside {Ω : Env} {π : Path} {v : Value} {b : Bool}
    (h : sealedEnv b Ω) (hr : EnvRead Ω π v)
    (hne : v ≠ sealedPayload b ∧
      v ≠ .ifThenElse ⟨0⟩ b (.symbolic ⟨1⟩ ⟨true, .bool b⟩)
        (.symbolic ⟨1⟩ (.val (.bool b))) ∧
      v ≠ .symbolic ⟨1⟩ ⟨true, .bool b⟩) :
    PathElem.var ∉ π.projs ∧ sealedSafe b v := by
  have hn : PathElem.var ∉ π.projs := by
    apply sealed_no_var h hr
    intro Q hQ
    rcases sealed_payload_read hQ with he | he | he
    · exact hne.1 he
    · exact hne.2.1 he
    · exact hne.2.2 he
  exact ⟨hn, sealed_envRead h hr hn⟩

private theorem sealed_sequence {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {v w : Value} {τs : List BC.Value} {b : Bool}
    (hs : subtypedValSequence D Δ Γ Α Λ S v τs w) (h : sealedSafe b v) :
    sealedSafe b w := by
  induction τs generalizing Λ v with
  | nil => subst w; exact h
  | cons τ τs ih =>
      obtain ⟨mid, ht, he, hrest⟩ := hs
      exact ih hrest (sealedSafe_subtype ht h)

private theorem sealed_directEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {b : Bool} (h : sealedEnv b Ω)
    (ha : BC.LftLive Γ ⟨"a"⟩) (he : DirectReorgEnd D Δ Γ S Ω Ω') :
    sealedEnv b Ω' := by
  have step : ∀ {π old new}, EnvRead Ω π old → EnvWrite Ω π new Ω' →
      (old ≠ sealedPayload b ∧
        old ≠ .ifThenElse ⟨0⟩ b (.symbolic ⟨1⟩ ⟨true, .bool b⟩)
          (.symbolic ⟨1⟩ (.val (.bool b))) ∧
        old ≠ .symbolic ⟨1⟩ ⟨true, .bool b⟩) →
      (sealedSafe b old → sealedSafe b new) → sealedEnv b Ω' := by
    intro π old new hr hw hn ht
    obtain ⟨hn, hs⟩ := sealed_outside h hr hn
    exact sealed_envWrite hw h hn (ht hs)
  cases he with
  | deadMutBorrow hr hw | deadShrBorrow hr hw =>
      apply step hr hw (by simp [sealedPayload])
      simp only [sealedSafe]
      exact id
  | shrBorrowKeep hr hd hl hw | mutBorrowKeep hr hd hl hw
  | shrBorrowKill hr hd hw | fakeMutLoan hr hd hw | cyclicMutLoan hr hd hw
  | cyclicMutBorrowKeep hr hw | resLoanKeep hr hd hl hw | resBorrowKeep hr hd hl hw
  | cyclicResBorrowKeep hr hd hl hw | activatedResLoan hr heα heβ hw
  | activatedResBorrow hr heα heβ hw =>
      apply step hr hw (by simp [sealedPayload])
      simp only [sealedSafe, Option.mem_def, reduceCtorEq, false_implies, implies_true, imp_self]
  | @shrLoan π vis ℓ α inner hr hd hw =>
      have hn : Value.shrLoan vis ℓ α inner ≠ sealedPayload b := by
        intro heq
        simp only [sealedPayload, Value.shrLoan.injEq] at heq
        obtain ⟨rfl, rfl, rfl, hinner⟩ := heq
        exact hd.not_live ha
      apply step hr hw ⟨hn, by simp⟩
      simp only [sealedSafe]
      exact id
  | virtualMutLoan hr hd hstatus hs hos hseq hw =>
      apply step hr hw (by simp [sealedPayload])
      intro hv
      simp only [sealedSafe] at hv ⊢
      exact sealed_sequence hseq hv
  | mutBorrowKill hb hl hd hdead hstatus hwb hs hos hseq hwl
  | cyclicMutBorrow hb hl hd hwb hs hos hseq hwl =>
      obtain ⟨hnb, hsb⟩ := sealed_outside h hb (by simp [sealedPayload])
      obtain ⟨hnl, hsl⟩ := sealed_outside h hl (by simp [sealedPayload])
      have hfirst := sealed_envWrite hwb h hnb
        (by simp only [sealedSafe, Option.mem_def, reduceCtorEq, false_implies, implies_true])
      apply sealed_envWrite hwl hfirst hnl
      simp only [sealedSafe] at hsb
      have hs := sealed_sequence hseq hsb
      split
      · simpa only [sealedSafe] using hs
      · exact hs
  | @mutBorrowCyclic π Q vis ℓ α₀ α_l α α'_l p f ts current current' hb hl hd hstatus hw hwb =>
      have hi : Read current Q (.mutLoan vis ℓ α₀ α_l f ts) := by
        obtain ⟨root, hroot, hinner⟩ := hl.split
        have he := hb.det hroot
        subst root
        exact hinner.after_child rfl
      obtain ⟨hn, hv⟩ := sealed_outside h hb (by simp [sealedPayload])
      obtain ⟨hnl, hvl⟩ := sealed_outside h hl (by simp [sealedPayload])
      simp only [sealedSafe] at hv
      have hQ : PathElem.var ∉ Q := by
        intro hm
        exact hnl (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      have hs := sealed_write hw hv hQ (by simp only [sealedSafe])
      exact sealed_envWrite hwb h hn (by simpa only [sealedSafe] using hs)
  | resBorrowActivate hl hb hdead hd hseq he_base he₀ hβ hvis he₁ he_future he₂ hwl hwb =>
      subst_vars
      obtain ⟨hnl, hsl⟩ := sealed_outside h hl (by simp [sealedPayload])
      obtain ⟨hnb, hsb⟩ := sealed_outside h hb (by simp [sealedPayload])
      simp only [sealedSafe] at hsl
      have hp := sealed_sequence hseq hsl
      have hf := sealed_envWrite hwl h hnl
        (by simp only [apply_ite (sealedSafe b), sealedSafe, ite_self])
      apply sealed_envWrite hwb hf hnb
      split
      · simpa only [sealedSafe] using hp
      · simpa only [sealedSafe] using hp
  | resBorrowCyclic hl hb hd he_base he₀ hw hβ hvis he₁ he_future he₂ hwl =>
      subst_vars
      obtain ⟨hnl, hsl⟩ := sealed_outside h hl (by simp [sealedPayload])
      have hr := hl.append (.resLoan rfl rfl hb)
      obtain ⟨hnb, hsb⟩ := sealed_outside h hr (by simp [sealedPayload])
      simp only [sealedSafe] at hsl
      have hQ : PathElem.var ∉ _ := fun hm =>
        hnb (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      have hp := sealed_write hw hsl hQ
        (by simp only [apply_ite (sealedSafe b), sealedSafe, ite_self])
      apply sealed_envWrite hwl h hnl
      simpa only [apply_ite (sealedSafe b), sealedSafe, ite_self] using hp
  | cyclicResBorrowMutReturn hl hb hd hw hseq hr hos hseqf heβ hev hwl =>
      subst_vars
      obtain ⟨hnl, hsl⟩ := sealed_outside h hl (by simp [sealedPayload])
      have hrb := hl.append (.cyclicResLoan rfl rfl hb)
      obtain ⟨hnb, hsb⟩ := sealed_outside h hrb (by simp [sealedPayload])
      simp only [sealedSafe] at hsl
      have hQ : PathElem.var ∉ _ := fun hm =>
        hnb (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      have hi := sealed_write hw hsl hQ
        (by simp only [sealedSafe, Option.mem_def, reduceCtorEq, false_implies, implies_true])
      have hp := sealed_sequence hseqf (sealed_sequence hseq hi)
      apply sealed_envWrite hwl h hnl
      split
      · simpa only [sealedSafe] using hp
      · exact hp
  | cyclicResBorrow hl hb hd hseq hwl hwb =>
      obtain ⟨hnl, hsl⟩ := sealed_outside h hl (by simp [sealedPayload])
      obtain ⟨hnb, hsb⟩ := sealed_outside h hb (by simp [sealedPayload])
      have hf := sealed_envWrite hwl h hnl (by simp only [sealedSafe])
      apply sealed_envWrite hwb hf hnb
      simp only [sealedSafe] at hsl ⊢
      exact sealed_sequence hseq hsl

private theorem sealed_symbol_end {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v : Value} {b : Bool}
    (h : Value.EndLifetimes D Γ (.symbolic ⟨1⟩ ⟨true, .bool b⟩) v) :
    v = .symbolic ⟨1⟩ ⟨true, .bool b⟩ := by
  cases h with
  | symbolic hs ht => cases hs; exact ht
  | lit hs | var hs | mutLoan hs | cyclicMutLoan hs | fakeMutLoan hs | shrLoan hs
  | shrBorrow hs | deadShrBorrowNone hs | deadShrBorrowSome hs | resBorrow hs
  | activatedResBorrow hs | cyclicResBorrow hs | resLoan hs | activatedResLoan hs
  | cyclicResLoan hs | box hs | botNone hs | botSome hs | tuple hs | mutBorrow hs
  | deadMutBorrowNone hs | deadMutBorrowSome hs | cyclicMutBorrow hs | virtualMutLoan hs
  | adt hs | cons hs | ifThenElse hs => cases hs

private theorem sealed_bc_symbol_end {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {τ : BC.Value} {b : Bool}
    (h : BC.Value.EndLifetimes D Γ (.symbolic ⟨1⟩ (.val (.bool b))) τ) :
    τ = .symbolic ⟨1⟩ (.val (.bool b)) := by
  cases h with
  | symbolic hs ht => cases hs; exact ht
  | lit hs | var hs | mutLoanDead hs | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs
  | shrBorrowDead hs | shrBorrowLive hs | resBorrow hs | resLoan hs | box hs | bot hs
  | tuple hs | mutBorrowDead hs | mutBorrowLive hs | adt hs
  | cons hs | ifThenElse hs => cases hs

private theorem sealed_payload_end {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v : Value} {b : Bool} (h : Value.EndLifetimes D Γ (sealedPayload b) v) :
    v = sealedPayload b := by
  cases h with
  | shrLoan hs ht hi =>
      cases hs
      cases hi with
      | ifThenElse hs ht' hi hc =>
          cases hs
          rw [sealed_symbol_end hi, sealed_bc_symbol_end hc] at ht'
          subst ht'
          exact ht
      | lit hs | var hs | mutLoan hs | cyclicMutLoan hs | fakeMutLoan hs | shrLoan hs
      | shrBorrow hs | deadShrBorrowNone hs | deadShrBorrowSome hs | resBorrow hs
      | activatedResBorrow hs | cyclicResBorrow hs | resLoan hs | activatedResLoan hs
      | cyclicResLoan hs | box hs | botNone hs | botSome hs | tuple hs | mutBorrow hs
      | deadMutBorrowNone hs | deadMutBorrowSome hs | cyclicMutBorrow hs | virtualMutLoan hs
      | adt hs | cons hs | symbolic hs => cases hs
  | lit hs | var hs | mutLoan hs | cyclicMutLoan hs | fakeMutLoan hs | ifThenElse hs
  | shrBorrow hs | deadShrBorrowNone hs | deadShrBorrowSome hs | resBorrow hs
  | activatedResBorrow hs | cyclicResBorrow hs | resLoan hs | activatedResLoan hs
  | cyclicResLoan hs | box hs | botNone hs | botSome hs | tuple hs | mutBorrow hs
  | deadMutBorrowNone hs | deadMutBorrowSome hs | cyclicMutBorrow hs | virtualMutLoan hs
  | adt hs | cons hs | symbolic hs => cases hs

private theorem sealed_valueEnd {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v w : Value} {b : Bool} (he : Value.EndLifetimes D Γ v w)
    (h : sealedSafe b v) : sealedSafe b w := by
  induction he with
  | var hs ht hi ih =>
      subst_vars
      simp only [sealedSafe] at h ⊢
      subst h
      exact sealed_payload_end hi
  | lit hs ht | symbolic hs ht | ifThenElse hs ht hi hc ih =>
      subst_vars
      simp only [sealedSafe] at h
  | mutLoan hs ht | cyclicMutLoan hs ht | shrBorrow hs ht | deadShrBorrowNone hs ht
  | resBorrow hs ht | cyclicResBorrow hs ht | botNone hs ht | deadMutBorrowNone hs ht =>
      subst_vars
      simp only [sealedSafe, Option.mem_def, reduceCtorEq, false_implies, implies_true]
  | fakeMutLoan hs ht hi ih | shrLoan hs ht hi ih | box hs ht hi ih
  | mutBorrow hs ht hc hi ih | cyclicMutBorrow hs ht hc hc' hi ih
  | virtualMutLoan hs ht hi hc hlen hcs ih | activatedResBorrow hs ht hc hc' hi ih
  | activatedResLoan hs ht hc hc' hc'' hi ih | cyclicResLoan hs ht hc hlen hcs hi ih
  | resLoan hs ht hc hi hc' hlen hcs ih =>
      subst_vars
      simp only [sealedSafe] at h ⊢
      exact ih h
  | botSome hs ht hi hc ih | deadShrBorrowSome hs ht hc hi ih
  | deadMutBorrowSome hs ht hc hc' hi ih =>
      subst_vars
      simp only [sealedSafe] at h ⊢
      intro w hw
      cases hw
      exact ih (h _ rfl)
  | @tuple source target vs vs' hs ht hlen hi ih
  | @adt source target T n αs τs ρs vs vs' hs ht hlenτ hτ hlen hi ih
  | @cons source target T n τs ρs vs vs' hs ht hlenτ hτ hlen hi ih =>
      subst_vars
      simp only [sealedSafe] at h ⊢
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      exact ih i (by omega) (h _ (List.getElem_mem (by omega)))

private theorem sealed_forall₂ {α : Type} {R : α → α → Prop} {P : α → Prop}
    {xs ys : List α} (hr : List.Forall₂ R xs ys)
    (ht : ∀ x y, R x y → P x → P y) (h : ∀ x ∈ xs, P x) :
    ∀ y ∈ ys, P y := by
  induction hr with
  | nil => simp
  | @cons x y xs ys hr hs ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hm
      · exact ht x _ hr (h _ (List.mem_cons_self ..))
      · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) z hm

private theorem sealed_envEnd {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {b : Bool} (he : Env.EndLifetimes D Γ Ω Ω')
    (h : sealedEnv b Ω) : sealedEnv b Ω' := by
  exact sealed_forall₂ he.2 (fun _ _ hr hv => sealed_valueEnd hr.2 hv) h

private theorem sealed_envSubtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {b : Bool} (hs : EnvSubtype D Δ Γ S Ω Ω')
    (h : sealedEnv b Ω) : sealedEnv b Ω' := by
  exact sealed_forall₂ hs.forall₂ (fun _ _ hr hv => sealedSafe_subtype hr.2 hv) h

private theorem sealed_placeEval {Γ : BC.LftCtx} {Ω : Env}
    {π π' : Path} {v out : Value} {P : Projs} {k : Capa} {b : Bool}
    (he : PlaceEval Γ Ω π v P k out π') (h : sealedEnv b Ω)
    (hv : sealedSafe b v) :
    sealedSafe b out ∨ out = .ifThenElse ⟨0⟩ b
      (.symbolic ⟨1⟩ ⟨true, .bool b⟩) (.symbolic ⟨1⟩ (.val (.bool b))) := by
  induction he with
  | base hp he => subst_vars; exact .inl hv
  | derefBox he hp hi ih | derefMutBorrow he hp hk hi ih
  | derefMutBorrowDerefCapa he hp hk hl hi ih | enterSharedLoan he hk hi ih
  | enterVirtualMutLoan he hk hi ih | enterFakeMutLoan he hi ih
  | enterActivatedResBorrow he hi ih | enterReservedLoan he hk hi ih
  | enterActivatedResLoan he hi ih =>
      subst_vars
      simp only [sealedSafe] at hv
      exact ih hv
  | enterDeadMutBorrow he hk hi ih | enterDeadShrBorrow he hk hi ih
  | enterVirtualBottom he hi ih =>
      subst_vars
      simp only [sealedSafe] at hv
      exact ih (hv _ rfl)
  | derefShrBorrow he hr hp hk hi ih =>
      rcases sealed_envRead_cases h hr with hs | ⟨Q, hQ⟩
      · simp only [sealedSafe] at hs
        exact ih hs
      · rcases sealed_payload_read hQ with hs | hs | hs
        · simp only [sealedPayload, Value.shrLoan.injEq] at hs
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
          exact .inr hi.ifThenElse_result
        · cases hs
        · cases hs
  | cyclicMutLoan he hr hi ih | cyclicResBorrow he hp hk hr hi ih =>
      have hs := (sealed_outside h hr (by simp [sealedPayload])).2
      simp only [sealedSafe] at hs
      exact ih hs
  | fieldTuple he hg hp hi ih | fieldAdt he hg hp hi ih =>
      subst_vars
      simp only [sealedSafe] at hv
      exact ih (hv _ (List.mem_of_getElem? hg))

private theorem sealed_place {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {π : Path} {out : Value} {k : Capa} {b : Bool}
    (he : Place Γ Ω p k out π) (h : sealedEnv b Ω) :
    sealedSafe b out ∨ out = .ifThenElse ⟨0⟩ b
      (.symbolic ⟨1⟩ ⟨true, .bool b⟩) (.symbolic ⟨1⟩ (.val (.bool b))) := by
  cases he with
  | base hf hl hi =>
      obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
      exact sealed_placeEval hi h (h _ hm)

private theorem sealed_subst {v : Value} {b : Bool} {σ : Lifetime → Lifetime}
    (hσ : σ ⟨"a"⟩ = ⟨"a"⟩) (h : sealedSafe b v) :
    sealedSafe b (v.substLifetimes σ) := by
  cases v with
  | lit | symbolic | ifThenElse =>
      simp only [sealedSafe] at h
  | var name inner =>
      simp only [sealedSafe] at h
      subst inner
      simp only [Value.substLifetimes, sealedSafe, sealedPayload,
        BC.Value.substLifetimes, Option.map_some, hσ]
  | tuple vs | adt T n cons αs τs vs =>
      simp only [Value.substLifetimes, sealedSafe] at h ⊢
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact sealed_subst hσ (h v hv)
  | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow =>
      simp only [Value.substLifetimes, sealedSafe]
  | mutBorrow ℓ a₀ a τ v | cyclicMutBorrow ℓ a p c v
  | virtualMutLoan a₀ a v f ts | fakeMutLoan a v | shrLoan vis ℓ a v
  | box v | resLoan res ℓ a₀ a p v vis b₀ β f ts
  | activatedResBorrow a p β f v | activatedResLoan a p c β f v
  | cyclicResLoan vis ℓ β₀ β f ts v =>
      simp only [Value.substLifetimes, sealedSafe] at h ⊢
      exact sealed_subst hσ h
  | deadMutBorrow a p c ov | deadShrBorrow a τ ov | bot ov τ =>
      cases ov with
      | none => simp only [Value.substLifetimes, sealedSafe, Option.mem_def, reduceCtorEq,
          false_implies, implies_true]
      | some v =>
          simp only [Value.substLifetimes, sealedSafe] at h ⊢
          intro w hw
          cases hw
          exact sealed_subst hσ (h v rfl)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    decreasing_tactic

private theorem sealed_envSubst {Ω : Env} {b : Bool} {σ : Lifetime → Lifetime}
    (hσ : σ ⟨"a"⟩ = ⟨"a"⟩) (h : sealedEnv b Ω) :
    sealedEnv b (Ω.substLifetimes σ) := by
  intro p hp
  rw [Env.bindings_substLifetimes] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact sealed_subst hσ (h q hq)

private theorem sealed_direct {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {b : Bool}
    (he : DirectReorg D Δ Γ S Ω Γ' S' Ω') (h : sealedEnv b Ω)
    (hf : (⟨"a"⟩ : Lifetime) ∈ Γ.frozen) :
    sealedEnv b Ω' ∧ (⟨"a"⟩ : Lifetime) ∈ Γ'.frozen := by
  cases he with
  | equiv hle hge hΩ =>
      subst Ω'
      exact ⟨h, hle.2.1 _ hf⟩
  | freshLifetime hnew hΓ hΩ =>
      subst_vars
      exact ⟨h, hf⟩
  | addConstraint ha hb hΓ hΩ =>
      subst_vars
      exact ⟨h, hf⟩
  | collapseLifetimes hσ heq hnot hfixed hΓ hΩ =>
      subst_vars
      have hfix := hfixed ⟨"a"⟩ (fun he => hnot (he ▸ hf))
      exact ⟨sealed_envSubst hfix h, Finset.mem_image.mpr ⟨_, hf, hfix⟩⟩
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst_vars
      have hfix := hfixed ⟨"a"⟩ hf
      exact ⟨sealed_envSubst hfix h, Finset.mem_image.mpr ⟨_, hf, hfix⟩⟩
  | subtype hΓ hs hl =>
      subst Γ'
      exact ⟨sealed_envSubtype hs h, hf⟩
  | @endLifetimes Alpha Ωe hctx he hΓ hr hn hc hend =>
      subst Γ'
      have hf' : (⟨"a"⟩ : Lifetime) ∈ (Γ.killSet Alpha).frozen := by
        rw [hctx.killSet_frozen]
        exact hf
      have ha : BC.LftLive (Γ.killSet Alpha) ⟨"a"⟩ := (Γ.killSet Alpha).frozenLive hf'
      have hs : sealedEnv b Ωe := by
        clear hn hc hend
        induction hr with
        | refl => exact h
        | tail hpre hstep ih => exact sealed_directEnd ih ha hstep
      exact ⟨sealed_envEnd hend hs, hf'⟩
  | freshSymbolic hnew hp hw hΓ =>
      rcases sealed_place hp h with hs | he
      · simp only [sealedSafe] at hs
      · cases he
  | addIfThenElseTrue hg hp hc hl hwf hw hΓ
  | addIfThenElseFalse hg hp hc hl hwf hw hΓ =>
      rcases sealed_place hg h with hs | he
      · simp only [sealedSafe] at hs
      · cases he

private theorem sealed_reorg {D : BC.DeclCtx} {Δ : TyVarCtx}
    {a c : BC.LftCtx × Env} {b : Bool}
    (he : Relation.ReflTransGen
      (fun s t : BC.LftCtx × Env => DirectReorg D Δ s.1 S s.2 t.1 S' t.2) a c)
    (h : sealedEnv b a.2) (hf : (⟨"a"⟩ : Lifetime) ∈ a.1.frozen) :
    sealedEnv b c.2 ∧ (⟨"a"⟩ : Lifetime) ∈ c.1.frozen := by
  induction he with
  | refl => exact ⟨h, hf⟩
  | tail hpre hstep ih => exact sealed_direct hstep ih.1 ih.2

private def sealedContext : BC.LftCtx :=
  ⟨{⟨"a"⟩}, {⟨"a"⟩}, ∅, by simp, by simp⟩

private def sealedTypes (b : Bool) : TyVarCtx :=
  ⟨fun _ => some (sealedPayload b).toBC, ∅⟩

private def sealedSource (b : Bool) : Env :=
  ⟨[.binding (.named "r") (reflectedFlagBorrow b),
    .binding (.named "opaque") (.var "X" (sealedPayload b))]⟩

private theorem sealed_source_read {b : Bool} {π : Path} {v : Value}
    (hr : EnvRead (sealedSource b) π v) :
    (π = ⟨0, []⟩ ∧ v = reflectedFlagBorrow b) ∨
    (π = ⟨1, []⟩ ∧ v = .var "X" (sealedPayload b)) ∨
    (π = ⟨1, [.var]⟩ ∧ v = sealedPayload b) ∨
    (π = ⟨1, [.var, .loan]⟩ ∧ v = reflectedFlagPayload b) ∨
    (π = ⟨1, [.var, .loan, .ifThenElse]⟩ ∧ v = .symbolic ⟨1⟩ ⟨true, .bool b⟩) := by
  obtain ⟨i, P⟩ := π
  cases hr with
  | base hl hi =>
      cases i with
      | zero =>
          change some (reflectedFlagBorrow b) = _ at hl
          cases hl
          have hleaf : ∀ e, (reflectedFlagBorrow b).childAt e = none := by
            intro e
            simp [reflectedFlagBorrow, Value.childAt]
          have hP := conditional_leaf_path hleaf hi
          change P = [] at hP
          subst P
          exact .inl ⟨rfl, conditional_leaf_read hleaf hi⟩
      | succ i =>
          cases i with
          | succ i =>
              change ([] : List (Binder × Value))[i]?.map Prod.snd = _ at hl
              cases hl
          | zero =>
              change some (Value.var "X" (sealedPayload b)) = _ at hl
              cases hl
              cases hi with
              | base hp he =>
                  dsimp only at hp
                  subst P
                  exact .inr (.inl ⟨rfl, he⟩)
              | var hv hp hi =>
                  cases hv
                  dsimp only at hp
                  subst P
                  have hr : EnvRead (reflectedFlagEnv b) ⟨1, _⟩ _ := .base rfl hi
                  rcases reflectedFlag_read hr with ⟨hp, he⟩ | ⟨hp, he⟩ | ⟨hp, he⟩ | ⟨hp, he⟩
                  · cases hp
                  · cases hp
                    exact .inr (.inr (.inl ⟨rfl, he⟩))
                  · cases hp
                    exact .inr (.inr (.inr (.inl ⟨rfl, he⟩)))
                  · cases hp
                    exact .inr (.inr (.inr (.inr ⟨rfl, he⟩)))
              | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
              | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
              | bot hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
              | cyclicResLoan hv | fieldTuple hv | fieldAdt hv | ifThenElse hv => cases hv

private theorem sealed_source_invariant (b : Bool) :
    Env.SimInvariant BC.DeclCtx.empty (sealedTypes b) sealedContext [] (sealedSource b) := by
  have hd : BC.DeclCtx.empty.WellFormed := by
    simp [BC.DeclCtx.WellFormed, BC.DeclCtx.empty, BC.DeclCtx.HasTypeDecl, BC.DeclCtx.HasFunDecl]
  have htype : (sealedPayload b).toBC.WellFormed BC.DeclCtx.empty (sealedTypes b).toBC := by
    cases b with
    | false | true =>
        simp [sealedPayload, Value.toBC, Literal.toBC]
        exact .refl rfl
  have hΔ : TyVarCtx.WellFormed BC.DeclCtx.empty (sealedTypes b) sealedContext := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro name τ he
      cases he
      cases b with
      | false | true => simp [sealedPayload, Value.toBC, BC.Value.hasNoVariable]
    · intro name τ he
      cases he
      cases b with
      | false | true =>
          simp [sealedPayload, Value.toBC, Literal.toBC]
          exact .refl rfl
    · intro name τ he
      cases he
      cases b with
      | false | true =>
          simp [sealedPayload, Value.toBC, BC.Value.AllFrozen, BC.LftFrozenOpt, sealedContext]
    · intro name h; cases h
    · intro name h; cases h
    · intro name h; cases h
  have hpayload : ∀ Α allowDead, (sealedPayload b).WellFormed BC.DeclCtx.empty
      (sealedTypes b) sealedContext Α allowDead := by
    intro Α allowDead
    refine ⟨by simp, trivial, ?_, ?_⟩
    · simp
    · simp only [CompatType, Value.toBC, Literal.toBC]
      exact .refl rfl
  have hborrow : (reflectedFlagBorrow b).WellFormed BC.DeclCtx.empty
      (sealedTypes b) sealedContext ∅ := by
    exact ⟨.refl rfl, .refl rfl, by simp, by simp⟩
  have hvar : (Value.var "X" (sealedPayload b)).WellFormed BC.DeclCtx.empty
      (sealedTypes b) sealedContext ∅ := by
    refine ⟨(sealedPayload b).toBC, rfl, hpayload _ _, .refl rfl, ?_, htype, fun h => h.elim⟩
    simp [sealedPayload, Value.Frozen, BC.LftFrozenOpt, sealedContext, BCValueAllFrozenDeep]
  have hloanOrigin {π v ℓ} (hr : EnvRead (sealedSource b) π v) (hi : v.loanId = some ℓ) :
      π = ⟨1, [.var]⟩ ∧ v = sealedPayload b := by
    rcases sealed_source_read hr with ⟨hp, hv⟩ | ⟨hp, hv⟩ | h | ⟨hp, hv⟩ | ⟨hp, hv⟩
    · subst v; cases hi
    · subst v; cases hi
    · exact h
    · subst v; cases hi
    · subst v; cases hi
  have hw : Env.WellFormedAndLive BC.DeclCtx.empty (sealedTypes b) sealedContext
      (sealedSource b) := by
    refine {
      declsWf := hd
      tyVarsWf := hΔ
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := ?_
      rbToRl := ?_
      crlToCrb := ?_
      crbToCrl := ?_
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      symbolicAgreement := ?_
      symbolicConditionalAgreement := ?_
      allLive := ?_ }
    · intro p hp
      simp only [sealedSource, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hborrow
      · exact hvar
    · intro π vis ℓ a₀ a f fs hr
      have hh := sealed_source_read hr
      simp [sealedPayload, reflectedFlagBorrow, reflectedFlagPayload] at hh
    · intro π ℓ a₀ a p c hr
      have hh := sealed_source_read hr
      simp [sealedPayload, reflectedFlagBorrow, reflectedFlagPayload] at hh
    · intro π vis ℓ a f fs hr
      have hh := sealed_source_read hr
      simp [sealedPayload, reflectedFlagBorrow, reflectedFlagPayload] at hh
    · intro π ℓ a p c v hr
      have hh := sealed_source_read hr
      simp [sealedPayload, reflectedFlagBorrow, reflectedFlagPayload] at hh
    · intro π res vis ℓ a₀ b₀ β a p f fs c hr
      have hh := sealed_source_read hr
      simp [sealedPayload, reflectedFlagBorrow, reflectedFlagPayload] at hh
    · intro π res ℓ a₀ a b₀ β p f fs hr
      have hh := sealed_source_read hr
      simp [sealedPayload, reflectedFlagBorrow, reflectedFlagPayload] at hh
    · intro π vis ℓ b₀ β f fs c hr
      have hh := sealed_source_read hr
      simp [sealedPayload, reflectedFlagBorrow, reflectedFlagPayload] at hh
    · intro π ℓ b₀ β f p fs hr
      have hh := sealed_source_read hr
      simp [sealedPayload, reflectedFlagBorrow, reflectedFlagPayload] at hh
    · intro π π' ℓ v v' hr hr' hi hi'
      exact (hloanOrigin hr' hi').1.trans (hloanOrigin hr hi).1.symm
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases sealed_source_read hr with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
      · cases hi
      · cases hi
      · cases hi
      · cases hi
      · cases hi
    · intro π ℓ P a₀ τ₀ a τ hr
      have hh := sealed_source_read hr
      simp only [sealedPayload, reflectedFlagBorrow, reflectedFlagPayload,
        reduceCtorEq, and_false, or_false] at hh
      obtain ⟨hp, he⟩ := hh
      cases he
      refine ⟨⟨1, [.var]⟩, ⟨1, [.var, .loan]⟩, true, some ⟨"a"⟩,
        reflectedFlagPayload b, reflectedFlagPayload b,
        .base rfl (.var rfl rfl (.base rfl rfl)), .refl rfl, .base rfl rfl, ?_⟩
      apply SharedSubtypeVT.ifThenElseElim rfl
      · apply SharedSubtypeVT.symbolicSubtype rfl rfl
        exact .lit rfl rfl (.refl rfl)
      · exact .refl rfl
    · intro π π' s lv lv' hr hr'
      have hh := sealed_source_read hr
      have hh' := sealed_source_read hr'
      simp only [sealedPayload, reflectedFlagBorrow, reflectedFlagPayload,
        reduceCtorEq, and_false, false_or] at hh hh'
      obtain ⟨hp, he⟩ := hh
      obtain ⟨hp', he'⟩ := hh'
      cases he; cases he'; rfl
    · intro π π' s lv β v τ hr hr'
      have hh := sealed_source_read hr
      have hh' := sealed_source_read hr'
      simp only [sealedPayload, reflectedFlagBorrow, reflectedFlagPayload,
        reduceCtorEq, and_false, false_or, or_false] at hh hh'
      obtain ⟨hp, he⟩ := hh
      obtain ⟨hp', he'⟩ := hh'
      cases he
      cases he'
    · simp [sealedSource, Env.AllValidLifetimes, Env.bindings, sealedPayload,
        reflectedFlagBorrow, Value.AllValidLifetimes, BC.Value.AllValidLifetimes,
        BC.LftLiveOpt, BC.LftLive, sealedContext]
  refine ⟨⟨hw, ?_, ?_⟩, ?_, ?_⟩
  · intro binder v hm he
    subst binder
    simp [sealedSource, Env.bindings] at hm
  · simp [Env.OuterFramesFrozen, sealedSource, Env.outFrames, Env.bindings]
  · apply Env.ClosedCycles.of_roots
    intro i v hl
    obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
    change (binder, v) ∈ (sealedSource b).bindings at hm
    simp only [sealedSource, Env.bindings, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .shrBorrow
    · apply Value.ClosedCycles.of_children (v := .var "X" (sealedPayload b)) trivial
      intro e c hc
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact .shrLoan (.ifThenElse .symbolic)
      | deref | loan | cycle | bot | field | ifThenElse => cases hc
  · apply Env.BorrowBound.acyclic (R := fun _ _ => False)
    · intro i v hl
      obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
      change (binder, v) ∈ (sealedSource b).bindings at hm
      simp only [sealedSource, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [reflectedFlagBorrow, Value.BorrowBound]
      · simp [sealedPayload, Value.BorrowBound]
    · intro a β c h
      exact h.elim
    · intro ℓ h
      exact h

private theorem sealed_root_not_conditional {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v : Value} {b : Bool}
    {s : SymbolId} {τ₀ τ₁ : BC.Value}
    (hw : v.WellFormed D Δ Γ S ∅ false) (hl : v.AllValidLifetimes Γ)
    (hc : Ω.ClosedCycles) (hr : EnvRead Ω ⟨i, []⟩ v)
    (hs : sealedSafe b v) (he : v.toBC = .ifThenElse s τ₀ τ₁) : False := by
  cases v with
  | ifThenElse => simp only [sealedSafe] at hs
  | mutLoan vis ℓ α₀ α f ts =>
      cases vis with
      | true => simp only [Value.toBC, reduceCtorEq] at he
      | false => exact (hw.2.1 rfl).not_live hl.2.1
  | cyclicResLoan vis ℓ β₀ β f ts inner =>
      cases vis with
      | true => simp only [Value.toBC, reduceCtorEq] at he
      | false => exact (hw.2.1 rfl).not_live hl.2.1
  | resLoan res ℓ α₀ α p inner vis β₀ β f ts =>
      cases res with
      | true => simp only [Value.toBC, reduceCtorEq] at he
      | false =>
          cases vis with
          | true => simp only [Value.toBC, reduceCtorEq] at he
          | false =>
              have hd := hw.2.2.2.2.2.2.2.2.1 rfl
              exact (hd.leDead hw.2.1).not_live hl.2.2.1
  | cyclicMutLoan vis ℓ α f ts =>
      obtain ⟨π_b, β, p, c, inner, hb, hpre⟩ := hc.1 hr
      have hlen := hpre.2.length_le
      change (π_b.projs ++ [PathElem.cycle]).length ≤ 0 at hlen
      simp at hlen
  | shrLoan vis ℓ α inner =>
      cases vis with
      | true => simp only [Value.toBC, reduceCtorEq] at he
      | false => simp [Value.WellFormed] at hw
  | resBorrow res ℓ α₀ α p ts β₀ β f =>
      cases res with
      | false | true => simp only [Value.toBC, reduceCtorEq] at he
  | adt T n cons αs τs vs =>
      cases cons with
      | true => simp only [Value.toBC, reduceCtorEq] at he
      | false =>
          cases αs with
          | none | some αs => simp only [Value.toBC, reduceCtorEq] at he
  | lit | symbolic | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | box | bot =>
      simp only [Value.toBC, reduceCtorEq] at he

private theorem sealed_endpoint_impossible {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {b : Bool} {s : SymbolId} {τ₀ τ₁ : BC.Value}
    (hi : Env.SimInvariant D Δ Γ S [] Ω) (hs : sealedEnv b Ω)
    (hm : ("r", BC.Value.ifThenElse s τ₀ τ₁) ∈ Ω.toBC.bindings) : False := by
  obtain ⟨⟨binder, v⟩, hb, hv⟩ := List.mem_filterMap.mp hm
  cases binder with
  | anon => cases hv
  | named name =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, hv⟩ := hv
      have hb' := Ω.curFrame_bindings_prefix.subset hb
      obtain ⟨i, hi', he'⟩ := List.mem_iff_getElem.mp hb'
      have hr : EnvRead Ω ⟨i, []⟩ v :=
        .base (by simp only [Env.lookup, List.getElem?_eq_getElem hi', he', Option.map_some])
          (.base rfl rfl)
      exact sealed_root_not_conditional
        (hi.core.wellFormedAndLive.bindingsWf _ hb')
        (hi.core.wellFormedAndLive.allLive _ hb') hi.closedCycles hr (hs _ hb') hv

private theorem sealed_source_safe (b : Bool) : sealedEnv b (sealedSource b) := by
  intro p hp
  simp only [sealedSource, Env.bindings, List.filterMap_cons, List.filterMap_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [reflectedFlagBorrow, sealedSafe]
  · simp only [sealedSafe]

private theorem sealed_impossible (b : Bool) {Ω' : Env}
    (hr : Reorg BC.DeclCtx.empty (sealedTypes b) sealedContext
      (sealedSource b) sealedContext Ω')
    (hi : Env.SimInvariant BC.DeclCtx.empty (sealedTypes b) sealedContext [] Ω')
    (he : Ω'.toBC = ⟨[
      ("r", .ifThenElse ⟨1⟩ (reflectedFlagBorrow b).toBC (reflectedFlagBorrow b).toBC),
      ("opaque", .var "X")]⟩) : False := by
  have hs := (sealed_reorg hr (sealed_source_safe b) (by simp [sealedContext])).1
  apply sealed_endpoint_impossible hi hs
  rw [he]
  exact List.mem_cons_self ..

/-- Both original exact-identity conditional branches fail for a frozen shared
loan sealed under an opaque variable. The actual BC flag access reads its stored
singleton view, but every finite operational reorganization preserves a shape
which has no accessible literal or symbolic flag. A full-invariant exact-image
endpoint would require a newly introduced physical conditional at a named root.
No invariant is assumed of intermediate environments or lifetime contexts. -/
theorem frozen_opaque_shared_flag_refutes_exact_identity_conditional (b : Bool) :
    ∃ (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (τ : BC.Value) (target : BC.Env),
      BC.DeclCtx.empty.WellFormed ∧
      Env.SimInvariant BC.DeclCtx.empty Δ Γ [] Ω ∧
      BC.EnvAccess Γ Ω.toBC ⟨"r", [.deref]⟩ .immut
        (.symbolic ⟨1⟩ (.val (.bool b))) ⟨0, [.deref]⟩ ∧
      BC.EnvAccess Γ Ω.toBC ⟨"r", []⟩ .mut τ ⟨0, []⟩ ∧
      BC.Compat BC.DeclCtx.empty τ τ ∧
      τ.AllValidLifetimes Γ ∧ τ.WellFormed BC.DeclCtx.empty Δ.toBC ∧
      BC.EnvWrite Ω.toBC ⟨0, []⟩ (.ifThenElse ⟨1⟩ τ τ) target ∧
      BC.DirectReorg BC.DeclCtx.empty Δ.toBC Γ Ω.toBC Γ target ∧
      ¬ ∃ Ω', Reorg BC.DeclCtx.empty Δ Γ Ω Γ Ω' ∧
        Env.SimInvariant BC.DeclCtx.empty Δ Γ [] Ω' ∧ Ω'.toBC = target := by
  let τ := (reflectedFlagBorrow b).toBC
  let target : BC.Env := ⟨[("r", .ifThenElse ⟨1⟩ τ τ), ("opaque", .var "X")]⟩
  have hview : (sealedSource b).toBC = ⟨[("r", τ), ("opaque", .var "X")]⟩ := by
    simp [sealedSource, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, Value.toBC, τ]
  have hflag : BC.EnvAccess sealedContext (sealedSource b).toBC
      ⟨"r", [.deref]⟩ .immut (.symbolic ⟨1⟩ (.val (.bool b))) ⟨0, [.deref]⟩ := by
    rw [hview]
    simp only [τ, reflectedFlagBorrow, Value.toBC]
    exact .base rfl rfl
      (.derefSharedBorrow rfl rfl rfl (Or.inl rfl) (.base rfl rfl rfl)) rfl
  have htarget : BC.EnvAccess sealedContext (sealedSource b).toBC ⟨"r", []⟩ .mut τ ⟨0, []⟩ := by
    rw [hview]
    exact .base rfl rfl (.base rfl rfl rfl) rfl
  have hl : τ.AllValidLifetimes sealedContext := by
    simp [τ, reflectedFlagBorrow, Value.toBC, BC.Value.AllValidLifetimes,
      BC.LftLiveOpt, BC.LftLive, sealedContext]
  have hw : τ.WellFormed BC.DeclCtx.empty (sealedTypes b).toBC := by
    simp [τ, reflectedFlagBorrow, Value.toBC]
  have hwrite : BC.EnvWrite (sealedSource b).toBC ⟨0, []⟩ (.ifThenElse ⟨1⟩ τ τ) target := by
    rw [hview]
    exact .base rfl (.base rfl rfl) rfl
  refine ⟨sealedTypes b, sealedContext, sealedSource b, τ, target,
    (sealed_source_invariant b).core.wellFormedAndLive.declsWf,
    sealed_source_invariant b, hflag, htarget, .refl rfl, hl, hw, hwrite, ?_, ?_⟩
  · cases b with
    | false => exact .addIfThenElseFalse hflag htarget (.refl rfl) hl hw hwrite rfl
    | true => exact .addIfThenElseTrue hflag htarget (.refl rfl) hl hw hwrite rfl
  · rintro ⟨Ω', hr, hi, he⟩
    exact sealed_impossible b hr hi he

end BorrowCheck.LLBCA

end
