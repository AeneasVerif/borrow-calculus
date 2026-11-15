/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.Layout — layout absorption for extended subtyping (B1b).

  Plain subtyping absorbs a change of the layout annotations of its endpoints by
  Subtype-Trans (`Value.LayoutEquivalent.subtypeRecCS`). ExtSubtype-Trans seals its
  premises, so the extended judgement absorbs layout changes structurally:
  - `Value.LayoutEquivalent.lifetimes_eq`: layout-equivalent types have the same
    lifetimes outside layout annotations, hence the same `no_forbidden` facts;
  - `Value.LayoutEquivalent.toExtSeal`: in a context without hide nor reveal,
    layout-equivalent well-formed types avoiding the forbidden lifetimes are extended
    subtypes of each other (the analogue of `subtypeRecCS`). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.WellFormed
public import BorrowCheck.BC.Proofs.LayoutEquivalent
public import BorrowCheck.BC.Proofs.FnPtrInst
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Collapse
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubstDecl
public import BorrowCheck.BC.Proofs.EndableSubst

@[expose] public section

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-! ### Lifetimes outside layout annotations -/

private theorem Values.lifetimes_eq_of_forall₂ {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), vs[i].lifetimes = (ws[i]'(hlen ▸ hi)).lifetimes) :
    vs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ = ws.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
  ext x
  simp only [Values.mem_foldl_lifetimes_iff, Finset.notMem_empty, false_or]
  constructor
  · rintro ⟨τ, hτ, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
    exact ⟨_, List.getElem_mem (hlen ▸ hi), h i hi ▸ hx⟩
  · rintro ⟨τ, hτ, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
    exact ⟨_, List.getElem_mem (hlen ▸ hi), (h i (hlen ▸ hi)).symm ▸ hx⟩

/-- Two bodies with the same lifetimes after every opening have the same lifetimes. -/
private theorem Value.lifetimes_eq_of_open {n : Nat} {a b : Value}
    (h : ∀ βs : List Lifetime, βs.length = n →
      (a.openBody (βs.map some)).lifetimes = (b.openBody (βs.map some)).lifetimes) :
    a.lifetimes = b.lifetimes := by
  have key : ∀ {a b : Value}, (∀ βs : List Lifetime, βs.length = n →
      (a.openBody (βs.map some)).lifetimes = (b.openBody (βs.map some)).lifetimes) →
      a.lifetimes ⊆ b.lifetimes := by
    intro a b h x hx
    obtain ⟨βs, hlen, -, hβ⟩ := Lifetime.exists_fresh_list {x} n
    have hx' := (Value.mem_lifetimes_openLft βs a 0 x).1 hx
    have hab := h βs hlen
    rw [Value.openBody, Value.openBody] at hab
    rw [hab] at hx'
    rcases (Value.mem_lifetimes_openLft βs b 0 x).2 hx' with hx' | hx'
    · exact hx'
    · exact absurd (Finset.mem_singleton_self x) (hβ x hx')
  exact Finset.Subset.antisymm (key h) (key fun βs hβ => (h βs hβ).symm)

/-- **Layout-equivalent types have the same lifetimes outside layout annotations.** -/
theorem Value.LayoutEquivalent.lifetimes_eq {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) : v.lifetimes = w.lifetimes := by
  induction h with
  | refl he => rw [he]
  | tuple hv hw hlen _ ih =>
      subst hv hw
      simp only [Value.lifetimes]
      exact Values.lifetimes_eq_of_forall₂ hlen ih
  | mutBorrow hv hw _ _ ihp ihc =>
      subst hv hw
      simp only [Value.lifetimes, ihp, ihc]
  | shrBorrow hv hw _ ih =>
      subst hv hw
      simp only [Value.lifetimes, ih]
  | mutLoan hv hw _ ih =>
      subst hv hw
      simp only [Value.lifetimes, ih]
  | shrLoan hv hw _ ih =>
      subst hv hw
      simp only [Value.lifetimes, ih]
  | resBorrow hv hw _ _ ihp ihf =>
      subst hv hw
      simp only [Value.lifetimes, ihp, ihf]
  | resLoan hv hw _ _ _ ihp ihc ihf =>
      subst hv hw
      simp only [Value.lifetimes, ihp, ihc, ihf]
  | box hv hw _ ih =>
      subst hv hw
      simp only [Value.lifetimes, ih]
  | adt hv hw _ hlen _ ih =>
      subst hv hw
      simp only [Value.lifetimes]
      rw [Values.lifetimes_eq_of_forall₂ hlen ih]
  | cons hv hw _ _ hlen _ ih =>
      subst hv hw
      simp only [Value.lifetimes]
      exact Values.lifetimes_eq_of_forall₂ hlen ih
  | bot hv hw _ =>
      subst hv hw
      simp only [Value.lifetimes]
  | fnPtr hv hw hlen _ _ ihs ih =>
      subst hv hw
      simp only [Value.lifetimes]
      rw [Value.lifetimes_eq_of_open ih, Values.lifetimes_eq_of_forall₂ hlen fun i hi =>
        Value.lifetimes_eq_of_open fun βs hβ => ihs βs hβ i hi]
  | ifThenElse hv hw _ _ ih₀ ih₁ =>
      subst hv hw
      simp only [Value.lifetimes, ih₀, ih₁]

/-- Layout-equivalent types avoid the same forbidden lifetimes. -/
theorem Value.LayoutEquivalent.noForbidden_iff {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) (Γ : ExtLftCtx) : Γ.NoForbidden v ↔ Γ.NoForbidden w := by
  simp only [ExtLftCtx.NoForbidden, h.lifetimes_eq]

/-- A lifetime map reaching `x` only from `x` keeps `x` out of the lifetimes outside layout
    annotations (the analogue of `Value.not_mem_allLifetimes_mapOpt`). -/
theorem Value.not_mem_lifetimes_mapOpt {g : Option Lifetime → Option Lifetime}
    {x : Lifetime} (hg : ∀ o, g o = some x → o = some x) (τ : Value)
    (h : x ∉ τ.lifetimes) : x ∉ (τ.mapOptLifetimes g).lifetimes := by
  have hv : ∀ a : Option LftVar, x ∉ LftVar.freeLifetimes a →
      x ∉ LftVar.freeLifetimes (LftVar.mapFree g a) := by
    intro a ha hm
    rcases a with _ | (b | b)
    · simp only [LftVar.mapFree] at hm
      cases hgo : g none with
      | none =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          cases hg none hgo
    · simp only [LftVar.mapFree] at hm
      cases hgo : g (some b) with
      | none =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          have := hg _ hgo
          simp only [Option.some.injEq] at this
          subst this
          exact ha (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    · simp [LftVar.mapFree, LftVar.freeLifetimes, LftVar.toFree?] at hm
  have hC : ∀ C : List LftVarConstraint, x ∉ LftVarConstraint.lifetimes C →
      x ∉ LftVarConstraint.lifetimes (LftVarConstraint.mapFree g C) := by
    intro C hC hm
    obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hm
    simp only [LftVarConstraint.mapFree, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    rcases hm with hm | hm
    · exact hv c₀.shorter (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inl h'⟩)) hm
    · exact hv c₀.longer (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inr h'⟩)) hm
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, x ∉ τ.lifetimes →
      x ∉ (τ.mapOptLifetimes g).lifetimes) →
      x ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ →
      x ∉ (τs.map (Value.mapOptLifetimes g)).foldl
        (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih h hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ (fun h' => h (Values.mem_foldl_lifetimes_iff.mpr
      (Or.inr ⟨τ₀, hτ₀, h'⟩))) hxτ
  induction τ using Value.induct with
  | lit | var | symbolic => simp [Value.mapOptLifetimes, Value.lifetimes]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.lifetimes] at h ⊢; exact hlist τs ih h
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimes, Value.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hv α h.1.1, ihp h.1.2⟩, ihc h.2⟩
  | shrBorrow α τ ih =>
      simp only [Value.mapOptLifetimes, Value.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨⟨hv α h.1.1.1.1, ihp h.1.1.1.2⟩, ihc h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimes, Value.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨hv α h.1.1.1, ihp h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | box τ ih =>
      simp only [Value.mapOptLifetimes, Value.lifetimes] at h ⊢; exact ih h
  | bot τ _ =>
      simp [Value.mapOptLifetimes, Value.lifetimes]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      refine ⟨fun hm => ?_, hlist τs ih h.2⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      refine hv a (fun h' => h.1 ?_) (by simpa [LftVar.freeLifetimes] using hm)
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨a, ha, by simpa [LftVar.freeLifetimes] using h'⟩
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimes, Value.lifetimes] at h ⊢
      exact hlist υs ihυ h
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hC C h.1.1, hlist τs ihs h.1.2⟩, ih h.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimes, Value.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-! ### Contexts without hide nor reveal -/

namespace ExtLftCtx

theorem NoForbidden.mono {Γ : ExtLftCtx} {τ τ' : Value} (h : Γ.NoForbidden τ)
    (hs : ∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) : Γ.NoForbidden τ' := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
  exact Finset.eq_empty_iff_forall_notMem.mp h x (Finset.mem_inter.mpr ⟨hs x h₁, h₂⟩)

theorem NoForbidden.seal {Γ : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ) :
    Γ.seal.NoForbidden τ := by
  unfold NoForbidden at h ⊢
  rw [seal_forbidden]
  exact h

theorem NoForbidden.sealIfDead {Γ : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ)
    (μ : LLBCA.ExtMode) (α β : Option Lifetime) : (μ.sealIfDead Γ α β).NoForbidden τ := by
  unfold NoForbidden at h ⊢
  rw [LLBCA.ExtMode.sealIfDead_forbidden]
  exact h

theorem NoForbidden.of_forbidden_sub {Γ Γ' : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ)
    (hs : Γ'.forbidden ⊆ Γ.forbidden) : Γ'.NoForbidden τ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
  exact Finset.eq_empty_iff_forall_notMem.mp h x (Finset.mem_inter.mpr ⟨h₁, hs h₂⟩)

/-- A lifetime occurring in a type avoiding the forbidden lifetimes is not forbidden. -/
theorem NoForbidden.notForbidden {Γ : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ)
    {a : Option Lifetime} (hs : ∀ x, a = some x → x ∈ τ.lifetimes) : Γ.NotForbidden a := by
  intro x hx hm
  exact Finset.eq_empty_iff_forall_notMem.mp h x (Finset.mem_inter.mpr ⟨hs x hx, hm⟩)

/-- A context without hide nor reveal splits into copies of itself. -/
theorem split_self (Θ : ExtLftCtx) (hH : Θ.hide = ∅) (hR : Θ.reveal = ∅) (n : Nat) :
    Θ.Split (List.replicate n Θ) := by
  have hrep : ∀ k : Fin (List.replicate n Θ).length, (List.replicate n Θ)[k] = Θ :=
    fun k => List.eq_of_mem_replicate (List.getElem_mem k.isLt)
  refine ⟨fun k => by rw [hrep], fun x hx => ?_, fun x hx => ?_, fun k j _ => ?_,
    fun k => ?_⟩
  · obtain ⟨k, -, hx⟩ := Finset.mem_biUnion.mp hx
    rw [hrep, hH] at hx
    exact absurd hx (Finset.notMem_empty x)
  · obtain ⟨k, -, hx⟩ := Finset.mem_biUnion.mp hx
    rw [hrep, hR] at hx
    exact absurd hx (Finset.notMem_empty x)
  · rw [hrep, hrep]
    simp [ExtLftCtx.exists, hH, hR]
  · rw [hrep]
    simp [ExtLftCtx.exists, hH, hR]

end ExtLftCtx

/-! ### Layout-equivalent types in a context without hide nor reveal -/

/-- The statement of `Value.LayoutEquivalent.toExtSeal`. Proof-only. -/
def LayoutSealMotive (μ : LLBCA.ExtMode) (D : DeclCtx) (v w : Value) : Prop :=
  ∀ (m : SubtypeMode) (Δ : TyVarCtx) (S : ExtLftCtx) (Α : LftSet), S.hide = ∅ → S.reveal = ∅ →
    v.ClosedIn [] → w.ClosedIn [] → v.WellFormedL D Δ → w.WellFormedL D Δ → S.NoForbidden v →
    LLBCA.ExtSubtype μ D Δ S Α m v w ∧ LLBCA.ExtSubtype μ D Δ S Α m w v

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
    Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
    Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
    Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
    Value.WellFormedL.bot_iff, Value.WellFormedL.ifThenElse_iff,
    Value.WellFormedL.adt_iff, Value.WellFormedL.cons_iff] at $hs*)

/-- The lifetimes of a component are lifetimes of the whole. -/
local macro "nf_sub" : tactic =>
  `(tactic| (intro x hx; simp only [Value.lifetimes, Finset.mem_union, hx, true_or, or_true]))

/- One step of the strong induction on `Value.nodes` behind
   `LayoutEquivalent.toExtSeal`: the structural induction handles every case but the
   opened function-pointer bodies, which use `IH`. -/
private theorem Value.LayoutEquivalent.toExtSeal_aux {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (N : Nat)
    (IH : ∀ v w : Value, v.nodes < N → LayoutEquivalent D v w → LayoutSealMotive μ D v w)
    (h : LayoutEquivalent D v w) : v.nodes ≤ N → LayoutSealMotive μ D v w := by
  induction h with
  | refl he =>
      subst he
      intro _ _ _ _ _ _ _ _ _ _ _ hnf
      exact ⟨.refl rfl rfl hnf, .refl rfl rfl hnf⟩
  | @tuple v w vs ws he₀ he₁ hlen hs ih =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      have hc : ∀ i (hi : i < vs.length), LLBCA.ExtSubtype μ D Δ S Α m vs[i] ws[i] ∧
          LLBCA.ExtSubtype μ D Δ S Α m ws[i] vs[i] := fun i hi =>
        ih i hi (hb i hi) m Δ S Α hH hR (by lcv_close) (by lcv_close)
          (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
          (hnf.mono fun x hx => by
            simp only [Value.lifetimes]
            exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, List.getElem_mem hi, hx⟩))
      constructor
      · exact .tuple rfl rfl hlen (ExtLftCtx.split_self S hH hR _) (List.length_replicate ..)
          fun i hi => by rw [List.getElem_replicate]; exact (hc i hi).1
      · exact .tuple rfl rfl hlen.symm (ExtLftCtx.split_self S hH hR _)
          (List.length_replicate ..) fun i hi => by
            rw [List.getElem_replicate]; exact (hc i (by omega)).2
  | mutBorrow he₀ he₁ hp hc ihp ihc =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt] at hnf ⊢
      unfold_wfr hw hw'
      have hna : S.NotForbidden a := hnf.notForbidden fun x hx => by
        subst hx; simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      have hp' := ihp (by omega) m Δ S.seal ∅ rfl rfl (by lcv_close) (by lcv_close) hw.2.1
        hw'.2.1 (hnf.seal.mono (by nf_sub))
      have hc' := ihc (by omega) m Δ S (LftSet.filterLe S.ctx a Α) hH hR (by lcv_close)
        (by lcv_close) hw.2.2 hw'.2.2 (hnf.mono (by nf_sub))
      refine ⟨.mutBorrow rfl rfl (.refl rfl) ⟨hna, hna⟩ hp'.2 ?_,
        .mutBorrow rfl rfl (.refl rfl) ⟨hna, hna⟩ hp'.1 ?_⟩
      · rw [LLBCA.ExtMode.sealIfDead_of_sealed hH hR]; exact hc'.1
      · rw [LLBCA.ExtMode.sealIfDead_of_sealed hH hR]; exact hc'.2
  | shrBorrow he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt] at hnf ⊢
      unfold_wfr hw hw'
      have hna : S.NotForbidden a := hnf.notForbidden fun x hx => by
        subst hx; simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      have hh := ih (by omega) m.share Δ S.seal ∅ rfl rfl (by lcv_close) (by lcv_close) hw hw'
        (hnf.seal.mono (by nf_sub))
      exact ⟨.shrBorrow rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.1,
        .shrBorrow rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.2⟩
  | mutLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt] at hnf ⊢
      unfold_wfr hw hw'
      have hna : S.NotForbidden a := hnf.notForbidden fun x hx => by
        subst hx; simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      have hh := ih (by omega) m Δ S.seal Α rfl rfl (by lcv_close) (by lcv_close) hw hw'
        (hnf.seal.mono (by nf_sub))
      exact ⟨.mutLoan rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.1,
        .mutLoan rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.2⟩
  | shrLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      rw [← LftVar.monadLift_eq_ofOpt] at hnf ⊢
      unfold_wfr hw hw'
      have hna : S.NotForbidden a := hnf.notForbidden fun x hx => by
        subst hx; simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      have hh := ih (by omega) m Δ S.seal (insert a Α) rfl rfl (by lcv_close) (by lcv_close)
        hw hw' (hnf.seal.mono (by nf_sub))
      exact ⟨.shrLoan rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.1,
        .shrLoan rfl rfl (.refl rfl) ⟨hna, hna⟩ hh.2⟩
  | resBorrow he₀ he₁ hp hf ihp ihf =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hnf ⊢
      unfold_wfr hw hw'
      have hna : S.NotForbidden a := hnf.notForbidden fun x hx => by
        subst hx; simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      have hnb : S.NotForbidden b := hnf.notForbidden fun x hx => by
        subst hx; simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      have hf' := ihf (by omega) m Δ S.seal ∅ rfl rfl (by lcv_close) (by lcv_close) hw.2.2
        hw'.2.2 (hnf.seal.mono (by nf_sub))
      have hp' := ihp (by omega) m Δ S.seal (LftSet.filterLe S.ctx b Α) rfl rfl (by lcv_close)
        (by lcv_close) hw.2.1 hw'.2.1 (hnf.seal.mono (by nf_sub))
      exact ⟨.resBorrow rfl rfl (.refl rfl) (.refl rfl) ⟨hna, hna, hnb, hnb⟩ hp'.1 hf'.2,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl) ⟨hna, hna, hnb, hnb⟩ hp'.2 hf'.1⟩
  | resLoan he₀ he₁ hp hc hf ihp ihc ihf =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hnf ⊢
      unfold_wfr hw hw'
      have hna : S.NotForbidden a := hnf.notForbidden fun x hx => by
        subst hx; simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      have hnb : S.NotForbidden b := hnf.notForbidden fun x hx => by
        subst hx; simp [Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      have hp' := ihp (by omega) m Δ S.seal ∅ rfl rfl (by lcv_close) (by lcv_close) hw.2.2.1
        hw'.2.2.1 (hnf.seal.mono (by nf_sub))
      have hc' := ihc (by omega) m Δ S (LftSet.filterLe S.ctx a Α) hH hR (by lcv_close)
        (by lcv_close) hw.2.2.2.1 hw'.2.2.2.1 (hnf.mono (by nf_sub))
      have hf' := ihf (by omega) m Δ S.seal Α rfl rfl (by lcv_close) (by lcv_close)
        hw.2.2.2.2 hw'.2.2.2.2 (hnf.seal.mono (by nf_sub))
      refine ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl) ⟨hna, hna, hnb, hnb⟩ hp'.2 ?_ hf'.1,
        .resLoan rfl rfl (.refl rfl) (.refl rfl) ⟨hna, hna, hnb, hnb⟩ hp'.1 ?_ hf'.2⟩
      · rw [LLBCA.ExtMode.sealIfDead_of_sealed hH hR]; exact hc'.1
      · rw [LLBCA.ExtMode.sealIfDead_of_sealed hH hR]; exact hc'.2
  | box he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      have hh := ih (by omega) m Δ S Α hH hR (by lcv_close) (by lcv_close) hw hw'
        (hnf.mono (by nf_sub))
      exact ⟨.box rfl rfl hh.1, .box rfl rfl hh.2⟩
  | @adt v w T T_d αs vs ws he₀ he₁ hd hlen hs ih =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.ClosedIn] at hlc
      rw [← LftVar.map_ofOpt_toFree?_of_closed hlc.1] at hnf ⊢
      unfold_wfr hw hw'
      have hnα : ∀ i (hi : i < (αs.map LftVar.toFree?).length),
          S.NotForbidden (αs.map LftVar.toFree?)[i] := fun i hi => hnf.notForbidden fun x hx => by
        simp only [Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
        refine Or.inl ⟨_, List.getElem_mem (by simpa using hi), ?_⟩
        rw [List.getElem_map] at hx
        simpa [LftVar.toFree?_ofOpt] using hx
      have hnτ : ∀ j (hj : j < vs.length), S.NoForbidden vs[j] := fun j hj =>
        hnf.mono fun x hx => by
          simp only [Value.lifetimes, Finset.mem_union]
          exact Or.inr (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, List.getElem_mem hj, hx⟩))
      have hv : ∀ i (hi : i < vs.length) m' p, LLBCA.ExtSubtypeV μ D Δ S.seal m' p vs[i] ws[i] ∧
          LLBCA.ExtSubtypeV μ D Δ S.seal m' p ws[i] vs[i] := by
        intro i hi m' p
        have hh := ih i hi (hb i hi) m' Δ S.seal ∅ rfl rfl (by lcv_close) (by lcv_close)
          (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
          (hnτ i hi).seal
        cases p with
        | covariant => exact ⟨.covariant hh.1, .covariant hh.2⟩
        | contravariant => exact ⟨.contravariant hh.2, .contravariant hh.1⟩
        | invariant => exact ⟨.invariant hh.1 hh.2, .invariant hh.2 hh.1⟩
      have hnτ' : ∀ j (hj : j < vs.length), S.NoForbidden ws[j] := fun j hj =>
        ((hs j hj).noForbidden_iff S).mp (hnτ j hj)
      constructor
      · exact .adt rfl rfl hd rfl hlen (fun i hi => LftComp.refl_self)
          (fun i hi => ⟨hnα i hi, hnα i hi⟩) (fun j hj => ⟨hnτ j hj, hnτ' j hj⟩)
          fun j hj => (hv j hj _ _).1
      · exact .adt rfl rfl hd rfl hlen.symm (fun i hi => LftComp.refl_self)
          (fun i hi => ⟨hnα i hi, hnα i hi⟩)
          (fun j hj => ⟨hnτ' j (by omega), hnτ j (by omega)⟩)
          fun j hj => (hv j (by omega) _ _).2
  | @cons v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      have hb : ∀ i (hi : i < vs.length), vs[i].nodes ≤ N := fun i hi => by
        have := Values.nodes_getElem_le vs i hi
        omega
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      have hc : ∀ i (hi : i < vs.length), LLBCA.ExtSubtype μ D Δ S Α m vs[i] ws[i] ∧
          LLBCA.ExtSubtype μ D Δ S Α m ws[i] vs[i] := fun i hi =>
        ih i hi (hb i hi) m Δ S Α hH hR (by lcv_close) (by lcv_close)
          (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))
          (hnf.mono fun x hx => by
            simp only [Value.lifetimes]
            exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, List.getElem_mem hi, hx⟩))
      constructor
      · exact .cons rfl rfl hlent ht hlenv (ExtLftCtx.split_self S hH hR _)
          (List.length_replicate ..) fun i hi => by
            rw [List.getElem_replicate]; exact (hc i hi).1
      · exact .cons rfl rfl hlent.symm (fun i hi => (ht i (by omega)).symm) hlenv.symm
          (ExtLftCtx.split_self S hH hR _) (List.length_replicate ..) fun i hi => by
            rw [List.getElem_replicate]; exact (hc i (by omega)).2
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro _ m Δ S Α _ _ _ _ _ _ _
      exact ⟨.bot rfl rfl (.bot rfl) (.symm (.bot rfl hc)) (fun _ => ⟨_, rfl⟩),
        .bot rfl rfl (.bot rfl) (.symm (.bot rfl hc.symm)) (fun _ => ⟨_, rfl⟩)⟩
  | @fnPtr v w n C τs τs' τ τ' he₀ he₁ hlen hs hτ =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      have hFS : S.forbidden ⊆ S.lifetimes := by
        intro x hx
        simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, hH, hR, Finset.empty_union] at hx
        exact Finset.mem_union_right _ hx
      -- the replacement of the dead lifetimes
      obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (S.lifetimes ∪
        (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes)
      have hγ' : γ ∉ S.lifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes := by
        simp only [Finset.mem_union, not_or] at hγ ⊢
        exact ⟨⟨hγ.1.1, hγ.2⟩, hγ.1.2⟩
      have hγF : γ ∉ S.forbidden := fun hm =>
        hγ (Finset.mem_union_left _ (Finset.mem_union_left _ (hFS hm)))
      set g := S.ctx.substDead γ with hg
      have hLE := (Value.LayoutEquivalent.fnPtr rfl rfl hlen hs hτ).mapOptLifetimes hD g
        hlc hlc' hw hw'
      simp only [Value.mapOptLifetimes] at hLE
      obtain ⟨hlenm, hsm, hτm⟩ := Value.LayoutEquivalent.fnPtr_inv hLE
      have hwm := (Value.WellFormedL.mapOptLifetimes_iff hD _ g hlc).mpr hw
      have hwm' := (Value.WellFormedL.mapOptLifetimes_iff hD _ g hlc').mpr hw'
      have hlcm := (Value.closedIn_mapOptLifetimes_iff g _).mpr hlc
      have hlcm' := (Value.closedIn_mapOptLifetimes_iff g _).mpr hlc'
      simp only [Value.mapOptLifetimes] at hwm hwm' hlcm hlcm'
      -- the opening lifetimes
      obtain ⟨βs, hlenβ, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((S.seal.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          (Value.fnPtr n C τs' τ').allLifetimes) n
      have hfrv : Fresh n βs ((S.seal.freshBelow γ).lifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes) :=
        Fresh.of_forall hlenβ hnd hfr
      have hfrw : Fresh n βs ((S.seal.freshBelow γ).lifetimes ∪
          (Value.fnPtr n C τs' τ').allLifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes) :=
        Fresh.of_forall hlenβ hnd fun β hβ hm => hfr β hβ (by
          simp only [Finset.mem_union] at hm ⊢
          rcases hm with (hm | hm) | hm
          · exact Or.inl (Or.inl hm)
          · exact Or.inr hm
          · exact Or.inl (Or.inr hm))
      have hβF : ∀ β ∈ βs, β ∉ S.forbidden := fun β hβ hm => hfr β hβ (by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        simpa [ExtLftCtx.freshBelow, ExtLftCtx.seal] using hm)
      have hβ' : (βs.map some).length = n := by rw [List.length_map]; exact hlenβ
      have hwβ := (Value.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm).mp hwm
      have hwβ' := (Value.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm').mp hwm'
      -- the premise contexts
      set Γ₂ := (S.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C)) with hΓ₂
      obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset (Γ₂.lifetimes ∪
        (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes ∪
        (Value.fnPtr n (LftVarConstraint.mapFree g C) (τs.map (Value.mapOptLifetimes g))
          (τ.mapOptLifetimes g)).allLifetimes ∪ βs.toFinset)
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hδ
      obtain ⟨⟨⟨⟨hδΓ, hδv⟩, hδw⟩, hδm⟩, hδβ⟩ := hδ
      have hδv' : δ ∉ Γ₂.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          (Value.fnPtr n C τs' τ').allLifetimes := by
        simp only [Finset.mem_union, not_or]; exact ⟨⟨hδΓ, hδv⟩, hδw⟩
      have hδw' : δ ∉ Γ₂.lifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes := by
        simp only [Finset.mem_union, not_or]; exact ⟨⟨hδΓ, hδw⟩, hδv⟩
      set Γ₃ := Γ₂.freshBelow δ with hΓ₃
      have hH₃ : Γ₃.hide = ∅ := by
        simp [Γ₃, Γ₂, ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
      have hR₃ : Γ₃.reveal = ∅ := by
        simp [Γ₃, Γ₂, ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
      have hF₃ : Γ₃.forbidden ⊆ S.forbidden := by
        intro x hx
        simpa [Γ₃, Γ₂, ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.freshBelow,
          ExtLftCtx.extend, ExtLftCtx.seal] using hx
      have hlive : ∀ ι ∈ βs, LftLive Γ₃.ctx ι := fun ι hι =>
        Finset.mem_insert_of_mem (LftCtx.mem_extend_replaced_live hwβ.1 (Or.inr hι))
      have hsat : Γ₃.ctx.SatisfiesList
          (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C)) := by
        intro c hc
        refine (Ctx.LeExcept.freshBelow_self Γ₂.ctx δ).lftLe
          (LftCtx.extend_satisfiesList_self (S.ctx.freshBelow γ) βs _ c hc) (fun z hz he => ?_)
        rw [Finset.mem_singleton.mp hz] at he
        rcases (LftVarConstraint.openFree_endpoints hc).1 δ he with h | h
        · exact hδβ h
        · exact hδm ((Value.allLifetimes_fnPtr_components (n := n)
            (τs := τs.map (Value.mapOptLifetimes g)) (τ := τ.mapOptLifetimes g)).1 δ h)
      -- the opened bodies avoid the forbidden lifetimes
      have hnfo : ∀ a : Value, (∀ y ∈ a.lifetimes, y ∈ (Value.fnPtr n C τs τ).lifetimes) →
          Γ₃.NoForbidden ((a.mapOptLifetimes g).openBody (βs.map some)) := by
        intro a ha
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
        have hxF := hF₃ hx₂
        rcases (Value.mem_lifetimes_openLft βs _ 0 x).2 hx₁ with hx₁ | hx₁
        · refine Value.not_mem_lifetimes_mapOpt (g := g)
            (fun o ho => LftCtx.substDead_eq_some ho fun he => hγF (he ▸ hxF)) a
            (fun hxa => ?_) hx₁
          exact Finset.eq_empty_iff_forall_notMem.mp hnf x
            (Finset.mem_inter.mpr ⟨ha x hxa, hxF⟩)
        · exact hβF x hx₁ hxF
      simp only [Value.ClosedIn] at hlcm hlcm'
      have hlcs := Values.LC_iff.mp hlcm.2.1
      have hlcs' := Values.LC_iff.mp hlcm'.2.1
      have hargs : ∀ k (hk : k < (τs.map (Value.mapOptLifetimes g)).length),
          LLBCA.ExtSubtype μ D Δ Γ₃ ∅ .fnptr
              ((τs.map (Value.mapOptLifetimes g))[k].openBody (βs.map some))
              ((τs'.map (Value.mapOptLifetimes g))[k].openBody (βs.map some)) ∧
            LLBCA.ExtSubtype μ D Δ Γ₃ ∅ .fnptr
              ((τs'.map (Value.mapOptLifetimes g))[k].openBody (βs.map some))
              ((τs.map (Value.mapOptLifetimes g))[k].openBody (βs.map some)) := by
        intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        have hb : (τs.map (Value.mapOptLifetimes g))[k].nodes < N := by
          have := Values.nodes_getElem_le τs k hk'
          rw [List.getElem_map, Value.nodes_mapOptLifetimes]
          omega
        refine IH _ _ (by rw [Value.openBody, Value.nodes_openLft]; exact hb) (hsm βs hlenβ k hk)
          .fnptr Δ Γ₃ ∅ hH₃ hR₃ (Value.LC_openLft hβ' _ [] (hlcs _ (List.getElem_mem hk)))
          (Value.LC_openLft hβ' _ [] (hlcs' _ (List.getElem_mem (hlenm ▸ hk))))
          (hwβ.2.1 _ (List.getElem_mem hk)) (hwβ'.2.1 _ (List.getElem_mem (hlenm ▸ hk))) ?_
        rw [List.getElem_map]
        refine hnfo _ fun y hy => ?_
        simp only [Value.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inr (Values.mem_foldl_lifetimes_iff.mpr
          (Or.inr ⟨_, List.getElem_mem hk', hy⟩)))
      have hret : LLBCA.ExtSubtype μ D Δ Γ₃ ∅ .fnptr ((τ.mapOptLifetimes g).openBody (βs.map some))
            ((τ'.mapOptLifetimes g).openBody (βs.map some)) ∧
          LLBCA.ExtSubtype μ D Δ Γ₃ ∅ .fnptr ((τ'.mapOptLifetimes g).openBody (βs.map some))
            ((τ.mapOptLifetimes g).openBody (βs.map some)) := by
        have hb : (τ.mapOptLifetimes g).nodes < N := by
          rw [Value.nodes_mapOptLifetimes]; omega
        refine IH _ _ (by rw [Value.openBody, Value.nodes_openLft]; exact hb) (hτm βs hlenβ)
          .fnptr Δ Γ₃ ∅ hH₃ hR₃ (Value.LC_openLft hβ' _ [] hlcm.2.2)
          (Value.LC_openLft hβ' _ [] hlcm'.2.2) hwβ.2.2 hwβ'.2.2 ?_
        refine hnfo _ fun y hy => ?_
        simp only [Value.lifetimes, Finset.mem_union]
        exact Or.inr hy
      have hnf' : S.NoForbidden (Value.fnPtr n C τs' τ') :=
        ((Value.LayoutEquivalent.fnPtr rfl rfl hlen hs hτ).noForbidden_iff S).mp hnf
      constructor
      · exact .fnPtr (Γ' := S.seal.freshBelow γ) (Γ'' := Γ₂) (Γ''' := Γ₃) (ιs := βs) hnf hnf'
          hγ rfl (by simp only [Value.mapOptLifetimes, hg]) (by simp only [Value.mapOptLifetimes, hg])
          hlenm hfrv hwβ'.1 rfl hδv' rfl hlenβ hlive hwβ.1 hsat (fun k hk => (hargs k hk).2)
          hret.1
      · exact .fnPtr (Γ' := S.seal.freshBelow γ) (Γ'' := Γ₂) (Γ''' := Γ₃) (ιs := βs) hnf' hnf
          hγ' rfl (by simp only [Value.mapOptLifetimes, hg])
          (by simp only [Value.mapOptLifetimes, hg]) hlenm.symm hfrw hwβ.1 rfl hδw' rfl hlenβ
          hlive hwβ'.1 hsat (fun k hk => (hargs k (by simpa [hlenm] using hk)).1) hret.2
  | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro hN m Δ S Α hH hR hlc hlc' hw hw' hnf
      simp only [Value.nodes] at hN
      simp only [Value.ClosedIn] at hlc
      unfold_wfr hw hw'
      have hh₀ := ih₀ (by omega) m Δ S Α hH hR (by lcv_close) (by lcv_close) hw.2.1 hw'.2.1
        (hnf.mono (by nf_sub))
      have hh₁ := ih₁ (by omega) m Δ S Α hH hR (by lcv_close) (by lcv_close) hw.2.2 hw'.2.2
        (hnf.mono (by nf_sub))
      exact ⟨.ifThenElse rfl rfl hh₀.1 hh₁.1, .ifThenElse rfl rfl hh₀.2 hh₁.2⟩

/-- **Layout-equivalent types are extended subtypes of each other** in a context without
    hide nor reveal, in both directions and every mode, when they are well formed and avoid
    the forbidden lifetimes (the analogue of `Value.LayoutEquivalent.subtypeRecCS`). -/
theorem Value.LayoutEquivalent.toExtSeal {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) : LayoutSealMotive μ D v w := by
  have key : ∀ N (v w : Value), v.nodes < N → LayoutEquivalent D v w →
      LayoutSealMotive μ D v w := by
    intro N
    induction N with
    | zero => exact fun v _ hv => absurd hv (Nat.not_lt_zero _)
    | succ N ihN =>
        intro v w hv h
        exact toExtSeal_aux hD N ihN h (by omega)
  exact key _ v w (Nat.lt_succ_self _) h

/-! ### Inversion of layout equivalence at a head constructor -/

namespace Value.LayoutEquivalent

variable {D : DeclCtx}

theorem mutBorrow_inv {α : Option LftVar} {p c w : Value}
    (h : LayoutEquivalent D (.mutBorrow α p c) w) :
    ∃ p' c', w = .mutBorrow α p' c' ∧ LayoutEquivalent D p p' ∧ LayoutEquivalent D c c' := by
  cases h with
  | refl he => exact ⟨p, c, he.symm, .refl rfl, .refl rfl⟩
  | mutBorrow he hw hp hc => cases he; exact ⟨_, _, hw, hp, hc⟩
  | tuple he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he | resLoan he | box he
  | adt he | cons he | bot he | fnPtr he | ifThenElse he => cases he

theorem shrBorrow_inv {α : Option LftVar} {a w : Value}
    (h : LayoutEquivalent D (.shrBorrow α a) w) :
    ∃ a', w = .shrBorrow α a' ∧ LayoutEquivalent D a a' := by
  cases h with
  | refl he => exact ⟨a, he.symm, .refl rfl⟩
  | shrBorrow he hw ha => cases he; exact ⟨_, hw, ha⟩
  | tuple he | mutBorrow he | mutLoan he | shrLoan he | resBorrow he | resLoan he | box he
  | adt he | cons he | bot he | fnPtr he | ifThenElse he => cases he

theorem mutLoan_inv {α : Option LftVar} {a w : Value}
    (h : LayoutEquivalent D (.mutLoan α a) w) :
    ∃ a', w = .mutLoan α a' ∧ LayoutEquivalent D a a' := by
  cases h with
  | refl he => exact ⟨a, he.symm, .refl rfl⟩
  | mutLoan he hw ha => cases he; exact ⟨_, hw, ha⟩
  | tuple he | mutBorrow he | shrBorrow he | shrLoan he | resBorrow he | resLoan he | box he
  | adt he | cons he | bot he | fnPtr he | ifThenElse he => cases he

theorem shrLoan_inv {α : Option LftVar} {a w : Value}
    (h : LayoutEquivalent D (.shrLoan α a) w) :
    ∃ a', w = .shrLoan α a' ∧ LayoutEquivalent D a a' := by
  cases h with
  | refl he => exact ⟨a, he.symm, .refl rfl⟩
  | shrLoan he hw ha => cases he; exact ⟨_, hw, ha⟩
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | resBorrow he | resLoan he | box he
  | adt he | cons he | bot he | fnPtr he | ifThenElse he => cases he

theorem resBorrow_inv {α β : Option LftVar} {p f w : Value}
    (h : LayoutEquivalent D (.resBorrow α p β f) w) :
    ∃ p' f', w = .resBorrow α p' β f' ∧ LayoutEquivalent D p p' ∧ LayoutEquivalent D f f' := by
  cases h with
  | refl he => exact ⟨p, f, he.symm, .refl rfl, .refl rfl⟩
  | resBorrow he hw hp hf => cases he; exact ⟨_, _, hw, hp, hf⟩
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resLoan he | box he
  | adt he | cons he | bot he | fnPtr he | ifThenElse he => cases he

theorem resLoan_inv {α β : Option LftVar} {p c f w : Value}
    (h : LayoutEquivalent D (.resLoan α p c β f) w) :
    ∃ p' c' f', w = .resLoan α p' c' β f' ∧ LayoutEquivalent D p p' ∧
      LayoutEquivalent D c c' ∧ LayoutEquivalent D f f' := by
  cases h with
  | refl he => exact ⟨p, c, f, he.symm, .refl rfl, .refl rfl, .refl rfl⟩
  | resLoan he hw hp hc hf => cases he; exact ⟨_, _, _, hw, hp, hc, hf⟩
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he | box he
  | adt he | cons he | bot he | fnPtr he | ifThenElse he => cases he

theorem box_inv {a w : Value} (h : LayoutEquivalent D (.box a) w) :
    ∃ a', w = .box a' ∧ LayoutEquivalent D a a' := by
  cases h with
  | refl he => exact ⟨a, he.symm, .refl rfl⟩
  | box he hw ha => cases he; exact ⟨_, hw, ha⟩
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | adt he | cons he | bot he | fnPtr he | ifThenElse he => cases he

theorem ifThenElse_inv {s : SymbolId} {a b w : Value}
    (h : LayoutEquivalent D (.ifThenElse s a b) w) :
    ∃ a' b', w = .ifThenElse s a' b' ∧ LayoutEquivalent D a a' ∧ LayoutEquivalent D b b' := by
  cases h with
  | refl he => exact ⟨a, b, he.symm, .refl rfl, .refl rfl⟩
  | ifThenElse he hw ha hb => cases he; exact ⟨_, _, hw, ha, hb⟩
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | adt he | cons he | bot he | fnPtr he => cases he

theorem tuple_inv {vs : List Value} {w : Value} (h : LayoutEquivalent D (.tuple vs) w) :
    ∃ ws, w = .tuple ws ∧ ∃ hlen : vs.length = ws.length,
      ∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] (ws[i]'(hlen ▸ hi)) := by
  cases h with
  | refl he => exact ⟨vs, he.symm, rfl, fun _ _ => .refl rfl⟩
  | tuple he hw hlen hs => cases he; exact ⟨_, hw, hlen, hs⟩
  | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | adt he | cons he | bot he | fnPtr he | ifThenElse he => cases he

theorem adt_inv {T : String} {αs : List (Option LftVar)} {vs : List Value} {w : Value}
    (h : LayoutEquivalent D (.adt T αs vs) w) :
    ∃ ws, w = .adt T αs ws ∧ ∃ hlen : vs.length = ws.length,
      ∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] (ws[i]'(hlen ▸ hi)) := by
  cases h with
  | refl he => exact ⟨vs, he.symm, rfl, fun _ _ => .refl rfl⟩
  | adt he hw _ hlen hs => cases he; exact ⟨_, hw, hlen, hs⟩
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | cons he | bot he | fnPtr he | ifThenElse he => cases he

theorem cons_inv {T : String} {n : Nat} {ts vs : List Value} {w : Value}
    (h : LayoutEquivalent D (.cons T n ts vs) w) :
    ∃ us ws, w = .cons T n us ws ∧ (∃ hlenτ : ts.length = us.length,
      ∀ i (hi : i < ts.length), Compat D ts[i] (us[i]'(hlenτ ▸ hi))) ∧
      ∃ hlen : vs.length = ws.length,
        ∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] (ws[i]'(hlen ▸ hi)) := by
  cases h with
  | refl he => exact ⟨ts, vs, he.symm, ⟨rfl, fun _ _ => .refl rfl⟩, rfl, fun _ _ => .refl rfl⟩
  | cons he hw hlenτ ht hlen hs => cases he; exact ⟨_, _, hw, ⟨hlenτ, ht⟩, hlen, hs⟩
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | adt he | bot he | fnPtr he | ifThenElse he => cases he

theorem bot_inv {a w : Value} (h : LayoutEquivalent D (.bot a) w) :
    ∃ a', w = .bot a' ∧ Compat D a a' := by
  cases h with
  | refl he => exact ⟨a, he.symm, .refl rfl⟩
  | bot he hw hc => cases he; exact ⟨_, hw, hc⟩
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | adt he | cons he | fnPtr he | ifThenElse he => cases he

theorem lit_inv {l : Literal.Ty} {w : Value} (h : LayoutEquivalent D (.lit l) w) :
    w = .lit l := by
  cases h with
  | refl he => exact he.symm
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | adt he | cons he | bot he | fnPtr he | ifThenElse he => cases he

theorem symbolic_inv {s : SymbolId} {l : Literal.Ty} {w : Value}
    (h : LayoutEquivalent D (.symbolic s l) w) : w = .symbolic s l := by
  cases h with
  | refl he => exact he.symm
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | adt he | cons he | bot he | fnPtr he | ifThenElse he => cases he

end Value.LayoutEquivalent

/-! ### Tidy extended contexts -/

/-- The hide and reveal lifetimes of `Γ` are lifetimes of `Γ`, are disjoint, and are not
    consumed (as `ExtLftCtx.WellFormed` requires, without its liveness conditions).
    Proof-only. -/
structure ExtLftCtx.Tidy (Γ : ExtLftCtx) : Prop where
  lifetimes : ∀ x ∈ Γ.exists, x ∈ Γ.lifetimes
  hideReveal : ∀ x ∈ Γ.hide, x ∉ Γ.reveal
  existsConsumed : ∀ x ∈ Γ.exists, x ∉ Γ.consumed

namespace ExtLftCtx.Tidy

variable {Γ : ExtLftCtx}

theorem toSeal (_ : Γ.Tidy) : Γ.seal.Tidy :=
  ⟨fun x hx => by simp [ExtLftCtx.seal, ExtLftCtx.exists] at hx,
    fun x hx => by simp [ExtLftCtx.seal] at hx,
    fun x hx => by simp [ExtLftCtx.seal, ExtLftCtx.exists] at hx⟩

theorem sealIfDead (h : Γ.Tidy) (μ : LLBCA.ExtMode) (α β : Option Lifetime) :
    (μ.sealIfDead Γ α β).Tidy := by
  rcases μ.sealIfDead_eq_or Γ α β with he | he
  · rw [he]; exact h
  · rw [he]; exact h.toSeal

theorem seal_lifetimes (h : Γ.Tidy) : Γ.seal.lifetimes = Γ.lifetimes := by
  apply Finset.Subset.antisymm
  · intro x hx
    simp only [ExtLftCtx.lifetimes, ExtLftCtx.seal, ExtLftCtx.forbidden, Finset.mem_union] at hx
    rcases hx with hx | (hx | hx)
    · exact Finset.mem_union_left _ hx
    · exact h.lifetimes x hx
    · exact Finset.mem_union_right _ hx
  · intro x hx
    simp only [ExtLftCtx.lifetimes, ExtLftCtx.seal, ExtLftCtx.forbidden, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)

/-- The children of a split are tidy. -/
theorem split_child (h : Γ.Tidy) {Γs : List ExtLftCtx} (hs : Γ.Split Γs) (k : Nat)
    (hk : k < Γs.length) : Γs[k].Tidy := by
  have hctx : Γs[k].ctx = Γ.ctx := hs.1 ⟨k, hk⟩
  have hcons : Γs[k].consumed = Γ.consumed ∪ (Γ.exists \ Γs[k].exists) := hs.2.2.2.2 ⟨k, hk⟩
  have hE := ExtMorph.Split.exists_sub hs k hk
  refine ⟨fun x hx => ?_, fun x hx hr => ?_, fun x hx hc => ?_⟩
  · rcases Finset.mem_union.mp (h.lifetimes x (hE hx)) with hl | hl
    · rw [← hctx] at hl; exact Finset.mem_union_left _ hl
    · rw [ExtLftCtx.lifetimes, hcons]; exact Finset.mem_union_right _ (Finset.mem_union_left _ hl)
  · exact h.hideReveal x (ExtMorph.Split.hide_sub hs k hk hx) (ExtMorph.Split.reveal_sub hs k hk hr)
  · rw [hcons] at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact h.existsConsumed x (hE hx) hc
    · exact (Finset.mem_sdiff.mp hc).2 hx

theorem kill (h : Γ.Tidy) (α : Option Lifetime) : (Γ.kill α).Tidy := by
  refine ⟨fun x hx => ?_, fun x hx hr => ?_, fun x hx hc => ?_⟩
  · simp only [ExtLftCtx.kill, ExtLftCtx.exists, Finset.mem_union, Finset.mem_inter] at hx
    have hl : x ∈ (Γ.ctx.kill α).live := by rcases hx with hx | hx <;> exact hx.2
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hl))
  · simp only [ExtLftCtx.kill, Finset.mem_inter] at hx hr
    exact h.hideReveal x hx.1 hr.1
  · simp only [ExtLftCtx.kill, ExtLftCtx.exists, Finset.mem_union, Finset.mem_inter] at hx hc
    rcases hx with hx | hx
    · exact h.existsConsumed x (Finset.mem_union_left _ hx.1) hc
    · exact h.existsConsumed x (Finset.mem_union_right _ hx.1) hc

theorem withHide (h : Γ.Tidy) {X : Finset Lifetime} (hX : X ⊆ Γ.hide) :
    (Γ.withHide X).Tidy := by
  refine ⟨fun x hx => ?_, fun x hx hr => h.hideReveal x (hX hx) hr, fun x hx hc => ?_⟩
  · simp only [ExtLftCtx.withHide, ExtLftCtx.exists, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact h.lifetimes x (Finset.mem_union_left _ (hX hx))
    · exact h.lifetimes x (Finset.mem_union_right _ hx)
  · simp only [ExtLftCtx.withHide, ExtLftCtx.exists, Finset.mem_union] at hx hc
    rcases hx with hx | hx
    · exact h.existsConsumed x (Finset.mem_union_left _ (hX hx)) hc
    · exact h.existsConsumed x (Finset.mem_union_right _ hx) hc

theorem withReveal (h : Γ.Tidy) {X : Finset Lifetime} (hX : X ⊆ Γ.reveal) :
    (Γ.withReveal X).Tidy := by
  refine ⟨fun x hx => ?_, fun x hx hr => h.hideReveal x hx (hX hr), fun x hx hc => ?_⟩
  · simp only [ExtLftCtx.withReveal, ExtLftCtx.exists, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact h.lifetimes x (Finset.mem_union_left _ hx)
    · exact h.lifetimes x (Finset.mem_union_right _ (hX hx))
  · simp only [ExtLftCtx.withReveal, ExtLftCtx.exists, Finset.mem_union] at hx hc
    rcases hx with hx | hx
    · exact h.existsConsumed x (Finset.mem_union_left _ hx) hc
    · exact h.existsConsumed x (Finset.mem_union_right _ (hX hx)) hc

theorem extendC (h : Γ.Tidy) (C : List LftOptConstraint) : (Γ.extendC C).Tidy := by
  refine ⟨fun x hx => ?_, fun x hx hr => ?_, fun x hx hc => ?_⟩
  · simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.exists, Finset.mem_union,
      Finset.mem_inter] at hx
    have hl : x ∈ (Γ.ctx.extend [] C).live := by rcases hx with hx | hx <;> exact hx.2
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hl))
  · simp only [ExtLftCtx.extendC, ExtLftCtx.extend, Finset.mem_inter] at hx hr
    exact h.hideReveal x hx.1 hr.1
  · simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.exists, Finset.mem_union,
      Finset.mem_inter] at hx hc
    rcases hx with hx | hx
    · exact h.existsConsumed x (Finset.mem_union_left _ hx.1) hc
    · exact h.existsConsumed x (Finset.mem_union_right _ hx.1) hc

/-- The kill-step context of ExtForgettable-MutableBorrow is tidy. -/
theorem forgetKill (h : Γ.Tidy) (β : Option Lifetime) :
    (⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ : ExtLftCtx).Tidy := by
  have hk := h.kill β
  refine ⟨fun x hx => ?_, fun x _ hr => by simp at hr, fun x hx hc => ?_⟩
  · simp only [ExtLftCtx.exists, Finset.union_empty] at hx
    rcases Finset.mem_union.mp (hk.lifetimes x (Finset.mem_union_left _ hx)) with hl | hl
    · exact Finset.mem_union_left _ hl
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hl)
  · simp only [ExtLftCtx.exists, Finset.union_empty] at hx
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hk.existsConsumed x (Finset.mem_union_left _ hx) hc
    · simp only [ExtLftCtx.kill, Finset.mem_inter] at hx
      exact h.hideReveal x hx.1 hc

end ExtLftCtx.Tidy

/-- The lifetimes outside layout annotations of the instantiated field types of a
    constructor are among the lifetime arguments, the existential arguments and the
    lifetimes of the type arguments. -/
theorem TypeDecl.fieldTypes_lifetimes {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat} {αs γs : List (Option Lifetime)}
    {τs : List Value} (hτs : ∀ τ ∈ τs, τ.Closed) {τ : Value}
    (hτ : τ ∈ T_d.fieldTypes n αs τs γs) {x : Lifetime} (hx : x ∈ τ.lifetimes) :
    some x ∈ αs ∨ some x ∈ γs ∨ ∃ τ' ∈ τs, x ∈ τ'.lifetimes := by
  let L : Finset Lifetime := (αs.filterMap id).toFinset ∪ (γs.filterMap id).toFinset ∪
    τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  let Ξ : LftCtx := ⟨L, ∅, ∅, (by simp), (by simp)⟩
  have hopt : ∀ a : Option Lifetime, (∀ y, a = some y → y ∈ L) → LftLiveOpt Ξ a := by
    intro a ha
    rcases a with _ | y
    · trivial
    · exact ha y rfl
  have hvalid := TypeDecl.fieldTypes_allLive hD hd (Γ := Ξ)
    (fun α hα => hopt α fun y hy => by
      subst hy
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa using hα)))
    (fun τ' hτ' => Value.allLive_of_lifetimes τ' (hτs τ' hτ') fun y hy =>
      Finset.mem_union_right _ (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ', hτ', hy⟩)))
    n (fun γ hγ => hopt γ fun y hy => by
      subst hy
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa using hγ))) hτ
  have hl : x ∈ L := Value.lifetimes_allLive hvalid x hx
  simp only [L, Finset.mem_union, List.mem_toFinset, List.mem_filterMap, id_eq,
    exists_eq_right, Values.mem_foldl_lifetimes_iff, Finset.notMem_empty, false_or] at hl
  rcases hl with (hl | hl) | hl
  · exact Or.inl hl
  · exact Or.inr (Or.inl hl)
  · exact Or.inr (Or.inr hl)

end BorrowCheck.BC

end
