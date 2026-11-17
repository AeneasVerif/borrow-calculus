module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned

@[expose] public section

/-! # `loans_landed` across the anonymous top bindings (proof layer)

Round m8 (moved here round m11 from `Rvalue/Rvalue.lean`, `reports/bc3-w1-m11.md`): the landing
kit `hp3` of the producers that push, pop or replace an anonymous binding keeping the hidden
lifetimes and anchors (the named bindings, which alone carry `loans_landed`'s obligations, are
kept). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- **`loans_landed` across the replacement of the anonymous top binding** (round m8, K-KIT):
    the named bindings are kept; the hidden lifetimes and anchors are kept (`hH`, `hA`). -/
theorem Env.LoansLanded.swapAnon_tuD {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {v w : Value}
    (h : Env.LoansLanded D Γ (Env.consAnon v Ω))
    (hH : ∀ a, a ∈ (Env.consAnon w Ω).hidden ↔ a ∈ (Env.consAnon v Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnon w Ω).anchors ↔ p ∈ (Env.consAnon v Ω).anchors) :
    Env.LoansLanded D Γ (Env.consAnon w Ω) := by
  intro j x r P α₀ hb hl hc
  cases j with
  | zero => simp [Env.bindings_consAnon] at hb
  | succ j =>
      have hb' : (Env.consAnon v Ω).bindings[j + 1]? = some (.named x, r) := by
        simpa [Env.bindings_consAnon] using hb
      refine (h (j + 1) x r P α₀ hb' hl ?_).of_chain_kst
        (Env.chain_congr_perm (fun a => (hH a).symm) (fun p => (hA p).symm) α₀).subset
      rcases hc with hc | ⟨hj, hf⟩
      · exact .inl ((hH α₀).mp hc)
      · refine .inr ⟨?_, hf⟩
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj ⊢
        exact hj

/-- **`loans_landed` across the pop of an anonymous top binding** keeping the hidden lifetimes
    and anchors (round m8, K-KIT). -/
theorem Env.LoansLanded.popAnon_tuD {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.LoansLanded D Γ (Env.consAnon v Ω))
    (hH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Env.consAnon v Ω).hidden)
    (hA : ∀ p, p ∈ Ω.anchors ↔ p ∈ (Env.consAnon v Ω).anchors) :
    Env.LoansLanded D Γ Ω := by
  intro j x r P α₀ hb hl hc
  have hb' : (Env.consAnon v Ω).bindings[j + 1]? = some (.named x, r) := by
    simpa [Env.bindings_consAnon] using hb
  refine (h (j + 1) x r P α₀ hb' hl ?_).of_chain_kst
    (Env.chain_congr_perm (fun a => (hH a).symm) (fun p => (hA p).symm) α₀).subset
  rcases hc with hc | ⟨hj, hf⟩
  · exact .inl ((hH α₀).mp hc)
  · refine .inr ⟨?_, hf⟩
    simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons]
    omega

/-- **`loans_landed` across the push of an anonymous binding** keeping the hidden lifetimes and
    anchors (round m8, K-KIT). -/
theorem Env.LoansLanded.pushAnon_tuD {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {w : Value}
    (h : Env.LoansLanded D Γ Ω)
    (hH : ∀ a, a ∈ (Env.consAnon w Ω).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon w Ω).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Env.consAnon w Ω) := by
  intro j x r P α₀ hb hl hc
  cases j with
  | zero => simp [Env.bindings_consAnon] at hb
  | succ j =>
      have hb' : Ω.bindings[j]? = some (.named x, r) := by
        simpa [Env.bindings_consAnon] using hb
      refine (h j x r P α₀ hb' hl ?_).of_chain_kst
        (Env.chain_congr_perm (fun a => (hH a).symm) (fun p => (hA p).symm) α₀).subset
      rcases hc with hc | ⟨hj, hf⟩
      · exact .inl ((hH α₀).mp hc)
      · refine .inr ⟨?_, hf⟩
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj
        omega

/-- **`loans_landed` after pushing a held value hiding no lifetime** (round m11: the operand
    pushes of literals and copies). Round m98I: the former `Env.SimInvariant.loansLanded_pushPlain_m11`,
    now from the old clause `h` instead of `sim_inv` (whose old clauses went through the temporary
    bridge): the old-clause twin of `Env.SimInvariant.outerPushPlain_m98I` for the call-argument path
    (plan item C). -/
theorem Env.LoansLanded.pushPlain_m98I {D : BC.DeclCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {u : Value} (h : Env.LoansLanded D Γ (Env.consAnonList held Ω))
    (hu : u.hidden = []) : Env.LoansLanded D Γ (Env.consAnonList (u :: held) Ω) := by
  have hT : Env.consAnonList (u :: held) Ω = Env.consAnon u (Env.consAnonList held Ω) := rfl
  rw [hT]
  refine Env.LoansLanded.pushAnon_tuD h (fun a => ?_) (fun p => ?_)
  · rw [Env.hidden_consAnon, hu, List.nil_append]
  · rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]

/-- **`loans_landed` across a change of the held values** keeping the hidden lifetimes and the
    anchors (round m11): the named bindings are shifted by the difference of the held counts, the
    current frame with them. -/
theorem Env.LoansLanded.heldShift_m11 {D : BC.DeclCtx} {Γ : LftCtx} {held held' : List Value}
    {Ω : Env} (h : Env.LoansLanded D Γ (Env.consAnonList held Ω))
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω).hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω).anchors ↔ p ∈ (Env.consAnonList held Ω).anchors) :
    Env.LoansLanded D Γ (Env.consAnonList held' Ω) := by
  intro j x r P α₀ hb hl hc
  by_cases hj : j < held'.length
  · rw [Env.consAnonList_bindings_getElem?_lt hj] at hb
    cases hb
  · have hb' : (Env.consAnonList held Ω).bindings[(j - held'.length) + held.length]? =
        some (.named x, r) := by
      rw [Env.consAnonList_bindings_getElem?_add]
      rw [show j = (j - held'.length) + held'.length by omega,
        Env.consAnonList_bindings_getElem?_add] at hb
      exact hb
    refine (h _ x r P α₀ hb' hl ?_).of_chain_kst
      (Env.chain_congr_perm (fun a => (hH a).symm) (fun p => (hA p).symm) α₀).subset
    rcases hc with hc | ⟨hj', hf⟩
    · exact .inl ((hH α₀).mp hc)
    · refine .inr ⟨?_, hf⟩
      rw [Env.consAnonList_curFrame_length] at hj' ⊢
      omega

end BorrowCheck.LLBCA

end
