module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynKit372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset

@[expose] public section

/-! # The per-depth syntactic clauses across a frame push and a frame pop (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 3). The clauses from depth `k + a` on of `Ω` are those
from depth `k + b` on of any `X` whose frames below depth `b` are those of `Ω` below depth `a`,
the anchor pairs growing (`Env.MbSynK_m372B.shift_m372B`, `Env.NfSynK_m372B.shift_m372B`): the call
entry pushes the callee's frame (`a = 1`, `b = 2`), the return pops it (`a = 2`, `b = 1`).
-/

namespace BorrowCheck.LLBCA

/-- The offset of depth `k + a` is the offset of depth `a` plus that of depth `k` of the frames
    below depth `a`. -/
theorem Env.outOffset_add_m372B (k : Nat) : ∀ (a : Nat) (Ω : Env),
    Call.Env.outOffset (k + a) Ω =
      Call.Env.outOffset a Ω + Call.Env.outOffset k (Env.outFrames^[a] Ω)
  | 0, Ω => by simp [Call.Env.outOffset]
  | a + 1, Ω => by
      have h := Env.outOffset_add_m372B k a Ω.outFrames
      rw [← Nat.add_assoc, Function.iterate_succ_apply]
      simp only [Call.Env.outOffset]
      omega

/-- **`outer_mb_syn` from depth `k + a` on of `Ω` is the clause from depth `k + b` on of `X`**, the
    frames below depth `b` of `X` those below depth `a` of `Ω`, the anchor pairs growing. -/
theorem Env.MbSynK_m372B.shift_m372B {F : Finset Lifetime} {k a b : Nat} {Ω X : Env}
    (h : Env.MbSynK_m372B F (k + a) Ω) (hout : Env.outFrames^[b] X = Env.outFrames^[a] Ω)
    (hA : ∀ p ∈ Ω.anchors, p ∈ X.anchors) : Env.MbSynK_m372B F (k + b) X := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hg
  rw [Env.outOffset_add_m372B, hout] at hi
  have hbX : X.bindings[i]? =
      (Env.outFrames^[b] X).bindings[i - Call.Env.outOffset b X]? := by
    rw [Env.iterate_outFrames_getElem?, Nat.add_sub_cancel' (by omega)]
  rw [hbX, hout, Env.iterate_outFrames_getElem?] at hb
  rcases h _ x root P ℓ α₀ α τ_p_0 τ_p w (by rw [Env.outOffset_add_m372B]; omega) hb hr
      ⟨hg.1, fun h' => hg.2 (Env.reach_mono_of_anchors subset_rfl hA h')⟩ with h1 | h2 | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · have hb' : X.bindings[i]? = some (.named x, root) := by
      rw [hbX, hout, Env.iterate_outFrames_getElem?]
      exact hb
    exact .inr (.inr (h3.anc_m372B hb' hA))

/-- **`outer_nf_syn` from depth `k + a` on of `Ω` is the clause from depth `k + b` on of `X`.** -/
theorem Env.NfSynK_m372B.shift_m372B {F : Finset Lifetime} {k a b : Nat} {Ω X : Env}
    (h : Env.NfSynK_m372B F (k + a) Ω) (hout : Env.outFrames^[b] X = Env.outFrames^[a] Ω)
    (hA : ∀ p ∈ Ω.anchors, p ∈ X.anchors) : Env.NfSynK_m372B F (k + b) X := by
  intro i x root P α₀ hi hb hs hg
  rw [Env.outOffset_add_m372B, hout] at hi
  have hbX : X.bindings[i]? =
      (Env.outFrames^[b] X).bindings[i - Call.Env.outOffset b X]? := by
    rw [Env.iterate_outFrames_getElem?, Nat.add_sub_cancel' (by omega)]
  rw [hbX, hout, Env.iterate_outFrames_getElem?] at hb
  rcases h _ x root P α₀ (by rw [Env.outOffset_add_m372B]; omega) hb hs hg with h1 | h2 | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · have hb' : X.bindings[i]? = some (.named x, root) := by
      rw [hbX, hout, Env.iterate_outFrames_getElem?]
      exact hb
    exact .inr (.inr (h3.anc_m372B hb' hA))

end BorrowCheck.LLBCA

end
