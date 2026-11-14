module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPhaseChains

@[expose] public section

/-! # Landing across the write of a landed value at a place (proof layer)

Round 47 (`reports/bc3-w1-r47.md`): the destination write of `held_loans_landed`'s producers
(`reports/bc3-w2-r47.md` §3.4): a value whose hard loans are landed relative to itself
(`Value.LandedAt` with the value as root) written at a path `Q` of a root keeps them landed
relative to the new root at `Q ++ P` (`Value.LandedAt.writeAt_tuD`), with no condition on `Q`:
off a folded spine at `Q` the whole subtree is off-spine. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A typing anchor of a value read at `Q` is one of the root at `Q ++ Q'`, when `Q` is on a folded
    spine of the root. -/
theorem Value.TypeAnchor.under_tuD {root v x : Value} {Q Q' : PathElems} {τ : BC.Value}
    (h : v.TypeAnchor D Q' x τ) (hr : Read root Q v) (hQ : root.FoldedSpineAlong Q) :
    root.TypeAnchor D (Q ++ Q') x τ := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  refine ⟨Q ++ Q₀, (Value.FoldedSpineAlong.append_iff_tuD hr).mpr ⟨hQ, hsp⟩, hr.append hrQ, ?_⟩
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr₀, hT, hk⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hr₀, hτ⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, hc, hlr, hτ⟩
  · exact .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, by simp, hr.append hr₀, hT, hk⟩
  · exact .inr (.inl ⟨α, τ_p, β, τ_f, c, by simp, hr.append hr₀, hτ⟩)
  · exact .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c, by simp, hr.append hr₀, hc, hlr, hτ⟩)

/-- **A landed value written at `Q` is landed below `Q` in the new root**, its hiding chains read
    in an environment keeping them (`hC`). -/
theorem Value.LandedAt.writeAt_tuD {E E' : Env} {root root' v : Value} {Q P : PathElems}
    {α₀ : Lifetime} (h : v.LandedAt D E P α₀) (hw : Write root Q v root')
    (hC : Env.ChainSubTuD E E') : root'.LandedAt D E' (Q ++ P) α₀ := by
  have hr : Read root' Q v := hw.readback
  by_cases hQ : root'.FoldedSpineAlong Q
  · rcases h with hns | ⟨Q', x, τ, S₁, S₂, A, rfl, hanc, hst⟩ |
        ⟨Q₀, R, u, rfl, hru, hu⟩ | ⟨Q₀, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr₀, hη⟩
    · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hr).mp hs).2
    · exact .inr (.inl ⟨Q ++ Q', x, τ, S₁, S₂, A, by simp, hanc.under_tuD hr hQ, hst⟩)
    · exact .inr (.inr (.inl ⟨Q ++ Q₀, R, u, by simp, hr.append hru, hu⟩))
    · refine .inr (.inr (.inr ⟨Q ++ Q₀, e, S, T, n, αs, τs, υs, ηs, ζ, φ, by simp,
        hr.append hr₀, ?_⟩))
      rcases hη with hη | ⟨η, hm, hc⟩
      · exact .inl hη
      · exact .inr ⟨η, hm, hC α₀ hc⟩
  · exact .inl fun hs => hQ (Value.FoldedSpineAlong.of_append_tuD hs)

/-- **The destination write**: at a path below the written slot `Q` the written value's landing
    (`hv`), elsewhere the old root's (`hold`, `Value.LandedAt.write_tuD`). -/
theorem Value.LandedAt.destination_tuD {E E' : Env} {root root' v u : Value} {Q P : PathElems}
    {α₀ : Lifetime} (hw : Write root Q v root') (hru : Read root Q u)
    (hv : ∀ P', P = Q ++ P' → v.LandedAt D E P' α₀) (hold : ¬ Q <+: P → root.LandedAt D E' P α₀)
    (hC : Env.ChainSubTuD E E') : root'.LandedAt D E' P α₀ := by
  by_cases hQ : Q <+: P
  · obtain ⟨P', rfl⟩ := hQ
    exact (hv P' rfl).writeAt_tuD hw hC
  · exact (hold hQ).write_tuD hw hru hQ

/-- **`loans_landed` across the store of a held value at a current-frame place**, the old value
    held instead (`Eval-Assign`, the destination write of a call's return): below the written slot
    the held value's landing (`held_loans_landed`), elsewhere the old root's. -/
theorem Env.LoansLanded.store_tuD {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root new v old : Value}
    {Q : PathElems} (h : Env.LoansLanded D Γ (Env.consAnon v Ω))
    (hh : Env.HeldLoansLanded D [v] Ω) (hl : Ω.lookup i = some root) (hr : Read root Q old)
    (hw : Write root Q v new) (hi : i < Ω.curFrame.bindings.length)
    (hH : ∀ a, a ∈ (Env.consAnon old (Ω.update i new)).hidden ↔ a ∈ (Env.consAnon v Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnon old (Ω.update i new)).anchors ↔
      p ∈ (Env.consAnon v Ω).anchors) :
    Env.LoansLanded D Γ (Env.consAnon old (Ω.update i new)) := by
  have hC : Env.ChainSubTuD (Env.consAnon v Ω) (Env.consAnon old (Ω.update i new)) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x r P α₀ hb hlP hc
  cases j with
  | zero => simp at hb
  | succ j =>
      simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
      have hc₀ : α₀ ∈ (Env.consAnon v Ω).hidden ∨
          ((Env.consAnon v Ω).curFrame.bindings.length ≤ j + 1 ∧ α₀ ∉ Γ.frozen) := by
        rcases hc with hc | ⟨hj, hf⟩
        · exact .inl ((hH α₀).mp hc)
        · refine .inr ⟨?_, hf⟩
          simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj ⊢
          omega
      by_cases hji : j = i
      · subst hji
        rw [hbind, List.getElem?_set_self hlt] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have hh₀ : α₀ ∈ (Env.consAnon v Ω).hidden := hc₀.resolve_right fun ⟨hj, _⟩ => by
          simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj
          omega
        refine Value.LandedAt.destination_tuD hw hr (fun P' hP => ?_) (fun hQ => ?_) hC
        · subst hP
          obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlP
          obtain ⟨w, hrw, hwn⟩ := Read.split hrn
          obtain rfl := Read.det hrw hw.readback
          exact hh 0 w P' α₀ rfl (Value.LandSubjectAt.of_read_tuD hwn hn) hh₀
        · have hl₀ : r₀.LandSubjectAt P α₀ :=
            Value.LandSubjectAt.write_tuD hlP (Write.reverse_tuD hw hr) hQ
          exact (h (j + 1) x r₀ P α₀ (by simpa using hget) hl₀ (.inl hh₀)).of_chain_kst (hC α₀)
      · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
        exact (h (j + 1) x r P α₀ (by simpa using hb) hlP hc₀).of_chain_kst (hC α₀)

end BorrowCheck.LLBCA

end
