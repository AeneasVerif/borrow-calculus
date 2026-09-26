module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Rvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.BorrowFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem tail_var_frozen {Γ₀ : BC.LftCtx} {Ω : Env} {v : Value}
    (h : ∀ b ∈ (Env.consAnon v Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem replace_literal_invariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {lv lv' : Literal}
    (h : Env.SimInvariant D Δ Γ [.lit lv] Ω) :
    Env.SimInvariant D Δ Γ [.lit lv'] Ω := by
  obtain ⟨⟨hw, hanon, houter⟩, hc, ha⟩ := h
  have hwBase : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using wf_tail_loanFree hw (by simp [Value.loans])
  refine ⟨⟨?_, hanon, houter⟩, ?_,
    Env.BorrowDepAcyclic.consAnon_noMutOrCyclicBorrow
      ha.tail_consAnonList Value.NoMutOrCyclicBorrow.lit⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_loanFree (v0 := Value.lit lv') hwBase rfl (by trivial) (by trivial)
  · exact Env.ClosedCycles.consAnon hc.tail_consAnonList Value.ClosedCycles.lit

/-- Arbitrary rvalues select the original-provenance operand witnesses.
Borrowing uses actual no-var writes; arithmetic discards only literal heads;
allocation retains the selected value inside its actual box. -/
theorem rvalue_sim_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {rv : BC.Rvalue} {τ : BC.Value} {Ω_r' : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hbc : BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBC = Ω_r' ∧ v.toBC = τ ∧ Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hw : Env.WellFormed D Δ Γ Ω :=
    hinv.core.wellFormedAndLive.toWellFormed
  have hc : Ω.ClosedCycles := hinv.closedCycles
  cases hbc with
  | resBorrow hrv hτ hacc hα hβ hab hpc hpf halp half hwr =>
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
        rvResBorrow_sim hinv hacc hα hβ hab hpc hpf halp half hwr
      obtain ⟨hout, hv⟩ := reserved_borrow_framed hw hc hvars he
      exact ⟨Ω', v, he, hi, hb, ht, hout, hv⟩
  | op hrv ho =>
      subst hrv
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        operand_sim_held_framed hf hcs hty ho hinv hvars
      exact ⟨Ω', v, .op rfl he, hi, hb, ht, hout, hv⟩
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
        rvMutBorrow_sim hinv hacc hcompat hwfτ hβ hαβ hwr
      obtain ⟨hout, hv⟩ := mut_borrow_framed hw hc hvars he
      exact ⟨Ω', v, he, hi, hb, ht, hout, hv⟩
  | shrBorrowFresh hrv hacc hβ hαβ hss hal_c hwr hτ =>
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
        rvShrBorrowFresh_sim hinv hacc hβ hαβ hss hal_c hwr
          hinv.core.wellFormedAndLive.declsWf
      obtain ⟨hout, hv⟩ := shared_borrow_framed hw hc hvars he
      exact ⟨Ω', v, he, hi, hb, ht, hout, hv⟩
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
        rvShrBorrowBorrow_sim hinv hacc hβ hαβ hproj hss hal_c
      obtain ⟨hout, hv⟩ := shared_borrow_framed hw hc hvars he
      exact ⟨Ω', v, he, hi, hb, ht, hout, hv⟩
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
        rvShrBorrowLoan_sim hinv hacc hβ hαβ hproj hss hal_c
      obtain ⟨hout, hv⟩ := shared_borrow_framed hw hc hvars he
      exact ⟨Ω', v, he, hi, hb, ht, hout, hv⟩
  | boolNeg hrv ho hτ =>
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        operand_sim_held_framed hf hcs hty ho hinv hvars
      obtain ⟨lv, heq, htype⟩ := hi.head_lit_inv ht
      subst v
      obtain ⟨b, rfl⟩ : ∃ b, lv = .bool b := by
        cases lv with
        | bool b => exact ⟨b, rfl⟩
        | u32 n => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at htype
        | i32 n => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at htype
      exact ⟨Ω', .lit (.bool (!b)), .boolNeg rfl he rfl,
        replace_literal_invariant hi, hb,
        by simp only [Value.toBC, BC.Literal.Val.toType, BC.Literal.Val.ty], hout,
        consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
          (tail_var_frozen hv)⟩
  | u32Add hrv ho₁ ho₂ hτ =>
      subst hrv
      subst hτ
      obtain ⟨Ω₁, v₁, he₁, hi₁, hb₁, ht₁, hout₁, hv₁⟩ :=
        operand_sim_held_framed hf hcs hty ho₁ hinv hvars
      obtain ⟨lv₁, heq₁, htype₁⟩ := hi₁.head_lit_inv ht₁
      subst v₁
      obtain ⟨n, rfl⟩ : ∃ n, lv₁ = .u32 n := by
        cases lv₁ with
        | u32 n => exact ⟨n, rfl⟩
        | bool b => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at htype₁
        | i32 n => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at htype₁
      have hi₁' := simInvariant_tail_lit hi₁
      rw [← hb₁] at ho₂
      obtain ⟨Ω₂, v₂, he₂, hi₂, hb₂, ht₂, hout₂, hv₂⟩ :=
        operand_sim_held_framed hf hcs hty ho₂ hi₁' (tail_var_frozen hv₁)
      obtain ⟨lv₂, heq₂, htype₂⟩ := hi₂.head_lit_inv ht₂
      subst v₂
      obtain ⟨m, rfl⟩ : ∃ m, lv₂ = .u32 m := by
        cases lv₂ with
        | u32 m => exact ⟨m, rfl⟩
        | bool b => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at htype₂
        | i32 m => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at htype₂
      exact ⟨Ω₂, .lit (.u32 (n + m)), .u32Add rfl he₁ he₂ rfl,
        replace_literal_invariant hi₂, hb₂,
        by simp only [Value.toBC, BC.Literal.Val.toType, BC.Literal.Val.ty], hout₂.trans hout₁,
        consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
          (tail_var_frozen hv₂)⟩
  | new hrv ho hτ =>
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        operand_sim_held_framed hf hcs hty ho hinv hvars
      obtain ⟨⟨hw, hanon, houter⟩, hc, -⟩ := hi
      refine ⟨Ω', .box v, .new rfl he rfl,
        ⟨⟨?_, hanon, houter⟩, ?_,
          EvalRv.borrowDepAcyclic hinv.borrowDepAcyclic (.new rfl he rfl)
            (wf_consAnon_box hw).toWellFormed⟩,
        hb, by simp only [Value.toBC, ht], hout, ?_⟩
      · simpa [Env.consAnonList] using wf_consAnon_box hw
      · exact Env.ClosedCycles.consAnon hc.tail_consAnonList
          (Value.ClosedCycles.box hc.head_consAnon)
      · exact stack_pack_var_frozen (vals := [v]) (by simp [varPayloads]) hv

end BorrowCheck.LLBCA.Call
