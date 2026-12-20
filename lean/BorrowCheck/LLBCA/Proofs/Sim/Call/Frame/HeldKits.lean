module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeldLanded

@[expose] public section

/-! # The P3D and kill-step kits across a change of the held values (proof layer)

Round 40 (`reports/bc3-w1-r40.md`): the explicit `hp3`/`hks` arguments of the `sim_inv` builders
(`Env.SimInvariant.Base.toSimH`, `…PreFlip.toSimH`, `…toSimB`) at the producers that only change
the anonymous held values on top of the current frame (Eval-CallPtr's drop of the function pointer,
the literal swap of an operand, a pushed copy, a boxed operand). The fields `tracked_uncrossable`,
`loans_landed`, `outer_prot_kill_forms` and `fks_view_kill_prot` read named bindings only, the
outer ones at positions relative to the current frame, so they only see the held values through
the hidden lifetimes and the anchor pairs (`Env.SimKitP3.shift_tuD`, `Env.SimKitKS.shift_tuD`). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: `E'` has the outer bindings of `E` at the same positions relative to the current
    frame, and the named bindings of its current frame are named bindings of `E`'s, own no
    mutable loan, or are named bindings of `E`'s written away from their mutable loans. -/
structure Env.SameNamedTuD (E E' : Env) : Prop where
  out : ∀ i, E'.bindings[i + E'.curFrame.bindings.length]? =
    E.bindings[i + E.curFrame.bindings.length]?
  outFrames : E'.outFrames = E.outFrames
  cur : ∀ j x r, j < E'.curFrame.bindings.length → E'.bindings[j]? = some (.named x, r) →
    (∃ i, i < E.curFrame.bindings.length ∧ E.bindings[i]? = some (.named x, r)) ∨
      (∀ P α₀, ¬ r.LandSubjectAt P α₀) ∨
      ∃ (i : Nat) (r₀ : Value) (W : PathElems) (y u : Value), i < E.curFrame.bindings.length ∧
        E.bindings[i]? = some (.named x, r₀) ∧ Write r₀ W y r ∧ Read r₀ W u ∧
        (∀ P α₀, r.LandSubjectAt P α₀ → ¬ W <+: P) ∧ ¬ y.HoldsLiveRes

/-- An outer position of `E'` is the shifted outer position of `E`. -/
theorem Env.SameNamedTuD.outer_of_tuD {E E' : Env}
    (h : ∀ i, E'.bindings[i + E'.curFrame.bindings.length]? =
      E.bindings[i + E.curFrame.bindings.length]?) {j : Nat}
    (hj : E'.curFrame.bindings.length ≤ j) :
    ∃ i, j = i + E'.curFrame.bindings.length ∧
      E'.bindings[j]? = E.bindings[i + E.curFrame.bindings.length]? :=
  ⟨j - E'.curFrame.bindings.length, by omega, by
    rw [← h]
    congr 1
    omega⟩

/-- An outer position of `E'` is the shifted outer position of `E`. -/
theorem Env.SameNamedTuD.outer_tuD {E E' : Env} (h : Env.SameNamedTuD E E') {j : Nat}
    (hj : E'.curFrame.bindings.length ≤ j) :
    ∃ i, j = i + E'.curFrame.bindings.length ∧
      E'.bindings[j]? = E.bindings[i + E.curFrame.bindings.length]? :=
  Env.SameNamedTuD.outer_of_tuD h.out hj

/-- **`tracked_uncrossable` keeps named bindings only.** -/
theorem Env.TrackedUncrossableD.sameNamed_tuD {L Φ : Nat → Finset Lifetime} {E E' : Env}
    (h : Env.TrackedUncrossableD D L Φ E) (hs : Env.SameNamedTuD E E') :
    Env.TrackedUncrossableD D L Φ E' := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ht
  cases k with
  | zero =>
      simp only [Function.iterate_zero, id] at ho hb
      obtain ⟨i, hi, hb'⟩ := hs.outer_tuD ho
      rw [hb'] at hb
      exact h 0 ⟨i + E.curFrame.bindings.length, π.projs⟩ x root ℓ α₀ α τ_p_0 τ_p w
        (by simp [Env.OutsideCurFrame]) hb hr ht
  | succ k =>
      rw [Function.iterate_succ_apply, hs.outFrames] at ho hb
      exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w (by rwa [Function.iterate_succ_apply])
        (by rwa [Function.iterate_succ_apply]) hr ht

/-- **`loans_landed` keeps named bindings only**, and reads the environment through its hidden
    lifetimes and anchor chains. -/
theorem Env.LoansLanded.sameNamed_tuD {Γ : BC.LftCtx} {E E' : Env} (h : Env.LoansLanded D Γ E)
    (hs : Env.SameNamedTuD E E') (hH : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden)
    (hA : ∀ p ∈ E.anchors, p ∈ E'.anchors) : Env.LoansLanded D Γ E' := by
  have hC : ∀ a, Env.chain E a ⊆ Env.chain E' a :=
    Env.chain_mono (fun x hx => (hH x).mpr hx) hA
  intro j x r P α₀ hb hl hc
  by_cases hj : E'.curFrame.bindings.length ≤ j
  · obtain ⟨i, -, hb'⟩ := hs.outer_tuD hj
    rw [hb'] at hb
    refine (h _ x r P α₀ hb hl ?_).of_chain_kst (hC α₀)
    rcases hc with hc | ⟨-, hf⟩
    · exact .inl ((hH α₀).mp hc)
    · exact .inr ⟨by omega, hf⟩
  · have hh : α₀ ∈ E.hidden := by
      rcases hc with hc | ⟨hc, -⟩
      · exact (hH α₀).mp hc
      · omega
    rcases hs.cur j x r (by omega) hb with ⟨i, hi, hb'⟩ | hn | ⟨i, r₀, W, y, u, hi, hb', hw, hr, hW, hyH⟩
    · exact (h i x r P α₀ hb' hl (.inl hh)).of_chain_kst (hC α₀)
    · exact absurd hl (hn P α₀)
    · have hl₀ : r₀.LandSubjectAt P α₀ :=
        Value.LandSubjectAt.write_tuD hl (Write.reverse_tuD hw hr) (hW P α₀ hl)
      exact ((h i x r₀ P α₀ hb' hl₀ (.inl hh)).write_tuD hw hr (hW P α₀ hl)
        fun h => absurd h hyH).of_chain_kst
        (hC α₀)

/-- **The kill-step fields keep named outer bindings only**, and read the environment through
    its hidden lifetimes and anchor pairs. -/
theorem Env.OuterProtKillForms.sameOuter_tuD {Δ : TyVarCtx} {Γ : BC.LftCtx} {E E' : Env}
    (h : Env.OuterProtKillForms D Δ Γ E)
    (hs : ∀ i, E'.bindings[i + E'.curFrame.bindings.length]? =
      E.bindings[i + E.curFrame.bindings.length]?)
    (hH : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (hA : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors)
    (hU : E'.upConstraints = E.upConstraints := by rfl) :
    Env.OuterProtKillForms D Δ Γ E' := by
  have hK : Env.hctx Γ E' = Env.hctx Γ E := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ E' = Env.prot Γ E := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ E' = Env.frz Γ E := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hfold ho hvis hh hp hnf
  obtain ⟨i, -, hb⟩ := Env.SameNamedTuD.outer_of_tuD hs ho
  set π₀ : Path := ⟨i + E.curFrame.bindings.length, π_b.projs⟩
  have hread : ∀ {ρ : Path} {y : Value}, ρ.pos = π_b.pos →
      (EnvRead E' ρ y ↔ EnvRead E ⟨π₀.pos, ρ.projs⟩ y) := fun hρ => by
    rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hρ, hb]
  rw [hK]
  rw [hP] at hp
  rw [hF] at hnf
  refine h π₀ ℓ α₀ a τ_p_0 τ_p w ((hread rfl).mp hr) ?_ (by simp [π₀, Env.OutsideCurFrame]) ?_
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh))) hp hnf
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩
    have hπ : (⟨π₀.pos, π_f.projs⟩ : Path) = π_f := by rw [← hpos]
    refine hfold ⟨⟨π_b.pos, π_f.projs⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprojs,
      (hread (ρ := ⟨π_b.pos, π_f.projs⟩) rfl).mpr (hπ ▸ hrQ), ?_⟩
    rwa [Env.chain_congr_perm hH hA α₀]
  · rintro ⟨x, v, hv, hvv⟩
    exact hvis ⟨x, v, by rw [hb]; exact hv, hvv⟩

/-- **P2-K-H keeps named outer bindings only** (round m287A; twin of
    `Env.OuterProtKillForms.sameOuter_tuD`). -/
theorem Env.OuterProtKillFormsH_m281I.sameOuter_tuD {Δ : TyVarCtx} {Γ : BC.LftCtx} {E E' : Env}
    (h : Env.OuterProtKillFormsH_m281I D Δ Γ E)
    (hs : ∀ i, E'.bindings[i + E'.curFrame.bindings.length]? =
      E.bindings[i + E.curFrame.bindings.length]?)
    (hH : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (hA : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors)
    (hU : E'.upConstraints = E.upConstraints := by rfl) :
    Env.OuterProtKillFormsH_m281I D Δ Γ E' := by
  have hK : Env.hctx Γ E' = Env.hctx Γ E := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ E' = Env.prot Γ E := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ E' = Env.frz Γ E := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr ho hvis ha hp hnf hne
  obtain ⟨i, -, hb⟩ := Env.SameNamedTuD.outer_of_tuD hs ho
  set π₀ : Path := ⟨i + E.curFrame.bindings.length, π_b.projs⟩
  have hread : ∀ {ρ : Path} {y : Value}, ρ.pos = π_b.pos →
      (EnvRead E' ρ y ↔ EnvRead E ⟨π₀.pos, ρ.projs⟩ y) := fun hρ => by
    rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hρ, hb]
  rw [hK]
  rw [hP] at hp
  rw [hF] at hnf
  refine h π₀ ℓ α₀ a τ_p_0 τ_p w ((hread rfl).mp hr) (by simp [π₀, Env.OutsideCurFrame]) ?_
    (List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp ha))) hp hnf hne
  rintro ⟨x, v, hv, hvv⟩
  exact hvis ⟨x, v, by rw [hb]; exact hv, hvv⟩

/-- **The gate G₂ keeps named outer bindings only.** -/
theorem Env.FksViewKillProt.sameOuter_tuD {Δ : TyVarCtx} {Γ : BC.LftCtx} {E E' : Env}
    (h : Env.FksViewKillProt D Δ Γ E)
    (hs : ∀ i, E'.bindings[i + E'.curFrame.bindings.length]? =
      E.bindings[i + E.curFrame.bindings.length]?)
    (hH : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (hA : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors)
    (hU : E'.upConstraints = E.upConstraints := by rfl) :
    Env.FksViewKillProt D Δ Γ E' := by
  have hK : Env.hctx Γ E' = Env.hctx Γ E := Env.hctx_congr hH hA hU
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hvis ho hh ha hf
  obtain ⟨i, -, hb⟩ := Env.SameNamedTuD.outer_of_tuD hs ho
  have hread : EnvRead E' π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ↔
      EnvRead E ⟨i + E.curFrame.bindings.length, π_b.projs⟩
        (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hb]
  rw [hK]
  refine h _ ℓ α₀ a τ_p_0 τ_p w (hread.mp hr) ?_ (by simp [Env.OutsideCurFrame])
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)))
    (fun hm => ha (List.mem_toFinset.mpr ((hH a).mpr (List.mem_toFinset.mp hm)))) hf
  rintro ⟨x, v, hv, hvv⟩
  exact hvis ⟨x, v, by rw [hb]; exact hv, hvv⟩

/-- Changing the held values keeps the named bindings. -/
theorem Env.SameNamedTuD.consAnonList_tuD (held held' : List Value) (Ω : Env) :
    Env.SameNamedTuD (Env.consAnonList held Ω) (Env.consAnonList held' Ω) := by
  refine ⟨fun i => ?_, by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList],
    fun j x r hj hb => ?_⟩
  · rw [Env.consAnonList_curFrame_length, Env.consAnonList_curFrame_length,
      show i + (held'.length + Ω.curFrame.bindings.length) =
        (i + Ω.curFrame.bindings.length) + held'.length by omega,
      show i + (held.length + Ω.curFrame.bindings.length) =
        (i + Ω.curFrame.bindings.length) + held.length by omega,
      Env.consAnonList_bindings_getElem?_add, Env.consAnonList_bindings_getElem?_add]
  · rw [Env.consAnonList_curFrame_length] at hj
    by_cases hl : j < held'.length
    · rw [Env.consAnonList_bindings_getElem?_lt hl] at hb
      cases hb
    · refine .inl ⟨(j - held'.length) + held.length, ?_, ?_⟩
      · rw [Env.consAnonList_curFrame_length]
        omega
      · rw [Env.consAnonList_bindings_getElem?_add]
        rw [show j = (j - held'.length) + held'.length by omega,
          Env.consAnonList_bindings_getElem?_add] at hb
        exact hb

/-- **The P3D kit across a change of the held values** keeping the hidden lifetimes, without
    losing anchor pairs. -/
theorem Env.SimKitP3.shift_tuD {Γ : BC.LftCtx} {held held' : List Value} {Ω : Env}
    (h : Env.SimKitP3 D Γ held Ω)
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω).hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p ∈ (Env.consAnonList held Ω).anchors, p ∈ (Env.consAnonList held' Ω).anchors)
    (hhl : Env.HeldLoansLanded D held' Ω) :
    Env.SimKitP3 D Γ held' Ω :=
  ⟨h.loansLanded.sameNamed_tuD (Env.SameNamedTuD.consAnonList_tuD held held' Ω) hH hA, hhl⟩

/-- **The kill-step kit across a change of the held values** keeping the hidden lifetimes and the
    anchor pairs. -/
theorem Env.SimKitKS.shift_tuD {Δ : TyVarCtx} {Γ : BC.LftCtx} {held held' : List Value}
    {Ω : Env} (h : Env.SimKitKS D Δ Γ held Ω)
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω).hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω).anchors ↔ p ∈ (Env.consAnonList held Ω).anchors) :
    Env.SimKitKS D Δ Γ held' Ω :=
  ⟨h.outerProtKillForms.sameOuter_tuD (Env.SameNamedTuD.consAnonList_tuD held held' Ω).out hH hA
      (by simp [Env.upConstraints_consAnonList]),
    h.fksViewKillProt.sameOuter_tuD (Env.SameNamedTuD.consAnonList_tuD held held' Ω).out hH hA
      (by simp [Env.upConstraints_consAnonList]),
    h.outerProtKillFormsH.sameOuter_tuD (Env.SameNamedTuD.consAnonList_tuD held held' Ω).out hH
      hA (by simp [Env.upConstraints_consAnonList])⟩

/-- **The kill-step kit across a step keeping the outer bindings** (relative to the current frame),
    the hidden lifetimes and the anchor pairs: the kill-step fields read outer bindings only. -/
theorem Env.SimKitKS.of_outer_tuD {Δ : TyVarCtx} {Γ : BC.LftCtx} {held held' : List Value}
    {Ω Ω' : Env} (h : Env.SimKitKS D Δ Γ held Ω)
    (hout : ∀ i, (Env.consAnonList held' Ω').bindings[i +
        (Env.consAnonList held' Ω').curFrame.bindings.length]? =
      (Env.consAnonList held Ω).bindings[i + (Env.consAnonList held Ω).curFrame.bindings.length]?)
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω').hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω').anchors ↔
      p ∈ (Env.consAnonList held Ω).anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimKitKS D Δ Γ held' Ω' :=
  ⟨h.outerProtKillForms.sameOuter_tuD hout hH hA (by simp [Env.upConstraints_consAnonList, hU]),
    h.fksViewKillProt.sameOuter_tuD hout hH hA (by simp [Env.upConstraints_consAnonList, hU]),
    h.outerProtKillFormsH.sameOuter_tuD hout hH hA (by simp [Env.upConstraints_consAnonList, hU])⟩

/-- The outer bindings across the update of a current-frame binding under a swapped anonymous
    binding. -/
theorem Env.outer_consAnon_update_tuD {Ω : Env} {i_l : Nat} {a b n : Value}
    (hl : i_l < Ω.curFrame.bindings.length) (i : Nat) :
    (Env.consAnon a (Ω.update i_l n)).bindings[i +
        (Env.consAnon a (Ω.update i_l n)).curFrame.bindings.length]? =
      (Env.consAnon b Ω).bindings[i + (Env.consAnon b Ω).curFrame.bindings.length]? := by
  have hc : ∀ (v : Value) (E : Env), (Env.consAnon v E).curFrame.bindings.length =
      E.curFrame.bindings.length + 1 := fun v E => by
    simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons]
  rw [hc, hc, Env.curFrame_bindings_length_update, Env.bindings_consAnon, Env.bindings_consAnon,
    ← Nat.add_assoc, List.getElem?_cons_succ, List.getElem?_cons_succ]
  obtain ⟨p, hp⟩ : ∃ p, Ω.bindings[i_l]? = some p := by
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hl]
    exact ⟨_, List.getElem?_eq_getElem hl⟩
  rw [Env.bindings_update Ω i_l n (b := p.1) (w := p.2) hp, List.getElem?_set_ne (by omega)]

/-- The outer bindings across the update of a current-frame binding with a pushed anonymous
    binding. -/
theorem Env.outer_consAnon_update_nil_tuD {Ω : Env} {i_l : Nat} {a n : Value}
    (hl : i_l < Ω.curFrame.bindings.length) (i : Nat) :
    (Env.consAnon a (Ω.update i_l n)).bindings[i +
        (Env.consAnon a (Ω.update i_l n)).curFrame.bindings.length]? =
      Ω.bindings[i + Ω.curFrame.bindings.length]? := by
  have hc : (Env.consAnon a (Ω.update i_l n)).curFrame.bindings.length =
      Ω.curFrame.bindings.length + 1 := by
    simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons,
      Env.curFrame_bindings_length_update]
  rw [hc, Env.bindings_consAnon, ← Nat.add_assoc, List.getElem?_cons_succ]
  obtain ⟨p, hp⟩ : ∃ p, Ω.bindings[i_l]? = some p := by
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hl]
    exact ⟨_, List.getElem?_eq_getElem hl⟩
  rw [Env.bindings_update Ω i_l n (b := p.1) (w := p.2) hp, List.getElem?_set_ne (by omega)]

/-- Equal outer frames have the same outer bindings relative to the current frame. -/
theorem Env.outer_of_outFrames_tuD {E E' : Env} (h : E'.outFrames = E.outFrames) (i : Nat) :
    E'.bindings[i + E'.curFrame.bindings.length]? =
      E.bindings[i + E.curFrame.bindings.length]? := by
  rw [E'.bindings_eq_curFrame_append, E.bindings_eq_curFrame_append,
    List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel, Nat.add_sub_cancel, ← Env.outFrames_bindings, ← Env.outFrames_bindings, h]

/-- A real `⊥` owns no landing subject. -/
theorem Value.not_loanAt_botNone_tuD {τ : BC.Ty} (P : PathElems) (α₀ : Lifetime) :
    ¬ (Value.bot none τ).LandSubjectAt P α₀ := by
  intro h
  obtain ⟨n, hn, hl⟩ := Value.LandSubjectAt.split_tuD h
  cases P with
  | nil =>
      obtain rfl := Read.det hn (.base rfl rfl)
      rcases hl with ((⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) |
        ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩) | hs
      · cases Read.det hr (.base rfl rfl)
      · cases Read.det hr (.base rfl rfl)
      · cases Read.det hr (.base rfl rfl)
      · obtain ⟨m, hm, hn'⟩ := Value.softLoanAt_iff.mp hs
        obtain rfl := Read.det hm (.base rfl rfl)
        exact hn'
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hn
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **The move of a current-frame binding out to a held value** (its binding a real `⊥`) keeps the
    named bindings. -/
theorem Env.SameNamedTuD.moveOut_tuD {Ω : Env} {i : Nat} {out : Value} {τ : BC.Ty}
    (hi : i < Ω.curFrame.bindings.length) :
    Env.SameNamedTuD (Env.consAnonList [] Ω)
      (Env.consAnonList [out] (Ω.update i (.bot none τ))) := by
  obtain ⟨p, hp⟩ : ∃ p, Ω.bindings[i]? = some p := by
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hi]
    exact ⟨_, List.getElem?_eq_getElem hi⟩
  have hbu := Env.bindings_update Ω i (.bot none τ) (b := p.1) (w := p.2) hp
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hp).1
  refine ⟨Env.outer_consAnon_update_nil_tuD hi, ?_, fun j x r hj hb => ?_⟩
  · change (Ω.update i (.bot none τ)).outFrames = Ω.outFrames
    exact Env.outFrames_update_of_lt Ω i _ hi
  · simp only [Env.consAnonList, Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons,
      Env.curFrame_bindings_length_update] at hj hb
    cases j with
    | zero => simp at hb
    | succ j =>
        rw [List.getElem?_cons_succ, hbu] at hb
        by_cases hji : j = i
        · subst hji
          rw [List.getElem?_set_self hlt] at hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, rfl⟩ := hb
          exact .inr (.inl Value.not_loanAt_botNone_tuD)
        · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
          exact .inl ⟨j, by simpa using hj, hb⟩

/-- **The free of a box at a current-frame place** (a real `⊥` written there, the content pushed)
    keeps the named bindings. -/
theorem Env.SameNamedTuD.freeWrite_tuD {Ω Ω₁ : Env} {π : Path} {u v : Value} {τ : BC.Ty}
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π (.bot none τ) Ω₁)
    (hi : π.pos < Ω.curFrame.bindings.length) :
    Env.SameNamedTuD (Env.consAnonList [] Ω) (Env.consAnonList [v] Ω₁) := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  cases hr with
  | base hl' hrd =>
  rw [hl] at hl'
  cases hl'
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  have hbu := Env.bindings_update Ω p out hget
  have hlt : p < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨Env.outer_consAnon_update_nil_tuD hi, ?_, fun j x r hj hb => ?_⟩
  · change (Ω.update p out).outFrames = Ω.outFrames
    exact Env.outFrames_update_of_lt Ω p _ hi
  · simp only [Env.consAnonList, Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons,
      Env.curFrame_bindings_length_update] at hj hb
    cases j with
    | zero => simp at hb
    | succ j =>
        rw [List.getElem?_cons_succ, hbu] at hb
        by_cases hjp : j = p
        · subst hjp
          rw [List.getElem?_set_self hlt] at hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          refine .inr (.inr ⟨j, root₀, W, .bot none τ, u, hi, hget, hwr, hrd, ?_, fun h => h⟩)
          rintro P α₀ hl ⟨T, rfl⟩
          obtain ⟨n, hn, hln⟩ := Value.LandSubjectAt.split_tuD hl
          obtain ⟨n₁, hn₁, hT⟩ := Read.split hn
          obtain rfl := Read.det hn₁ hwr.readback
          exact Value.not_loanAt_botNone_tuD T α₀ (Value.LandSubjectAt.of_read_tuD hT hln)
        · rw [List.getElem?_set_ne (Ne.symm hjp)] at hb
          exact .inl ⟨j, by simpa using hj, hb⟩

/-- **The P3D kit across a step keeping the named bindings** (`Env.SameNamedTuD`) and the hidden
    lifetimes, without losing anchor pairs. -/
theorem Env.SimKitP3.of_sameNamed_tuD {Γ : BC.LftCtx} {held held' : List Value} {Ω Ω' : Env}
    (h : Env.SimKitP3 D Γ held Ω)
    (hs : Env.SameNamedTuD (Env.consAnonList held Ω) (Env.consAnonList held' Ω'))
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω').hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p ∈ (Env.consAnonList held Ω).anchors, p ∈ (Env.consAnonList held' Ω').anchors)
    (hhl : Env.HeldLoansLanded D held' Ω') :
    Env.SimKitP3 D Γ held' Ω' :=
  ⟨h.loansLanded.sameNamed_tuD hs hH hA, hhl⟩

/-- The kill-step kit of a `sim_inv` state. -/
theorem Env.SimInvariant.kitKS_tuD {Δ : TyVarCtx} {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ held Ω) : Env.SimKitKS D Δ Γ held Ω :=
  ⟨h.outerProtKillForms, h.fksViewKillProt, h.outerProtKillFormsH⟩

end BorrowCheck.LLBCA

end
