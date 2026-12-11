module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LocalCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar

@[expose] public section

/-! # Shape-preserving writes

A write that replaces a node by a node with the same children and the same cyclic head
(e.g. ending the lifetime of a shared loan, `SL vis ℓ α v ↦ SL vis ℓ none v`) does not move
any cyclic loan or borrow: every path reading a cyclic value before the write reads a cyclic
value with the same key after it, and conversely. In particular `Value.ClosedCycles` and
`Env.CyclicResPairsUnderVar` are preserved, even when the write sits below a variable
wrapper (hidden shared loans may sit there, `Value.Frozen` exempting them). -/

namespace BorrowCheck.LLBCA

/-- Proof-only key of a cyclic node: kind, loan identifier, (for reserved cycles) the
    original lifetime, and the stored cyclic set. Non-cyclic values have no key. -/
def Value.cycleHead : Value → Option (Nat × LoanId × Option Lifetime × BC.LftSet)
  | .cyclicMutLoan _ ℓ Α_c _ _ _ => some (0, ℓ, none, Α_c)
  | .cyclicMutBorrow ℓ Α_c _ _ _ _ _ _ => some (1, ℓ, none, Α_c)
  | .cyclicResBorrow ℓ Α_c β₀ _ _ _ _ _ => some (2, ℓ, some β₀, Α_c)
  | .cyclicResLoan _ ℓ Α_c β₀ _ _ _ _ => some (3, ℓ, some β₀, Α_c)
  | _ => none

theorem Write.cycleHead_eq {v n out : Value} {P : PathElems}
    (h : Write v P n out) (hP : P ≠ []) : v.cycleHead = out.cycleHead := by
  cases h with
  | base hp _ => exact (hP hp).elim
  | var hv _ ho _ | derefBox hv _ ho _ | derefMutBorrow hv _ ho _ | pinnedMutBorrow hv _ ho _
  | cyclicMutBorrow hv _ ho _ | virtualMutLoan hv _ ho _
  | fakeMutLoan hv _ ho _ | bot hv _ ho _ | deadMutBorrow hv _ ho _ | deadShrBorrow hv _ ho _
  | shrLoan hv _ ho _ | activatedResBorrow hv _ ho _
  | resLoan hv _ ho _ | activatedResLoan hv _ ho _ | cyclicResLoan hv _ ho _
  | fieldTuple hv _ _ ho _ | fieldAdt hv _ _ ho _ | fieldVariants hv _ _ ho _
  | ifThenElse hv _ ho _ =>
      subst hv ho
      rfl

/-- Reads after a shape-preserving write come from reads before it. -/
theorem Write.sameShape_read_back {src out ov nv x : Value} {P R : PathElems}
    (hr : Read src P ov) (hw : Write src P nv out)
    (hhead : ov.cycleHead = nv.cycleHead) (hc : ∀ e, ov.childAt e = nv.childAt e)
    (hx : Read out R x) : ∃ y, Read src R y ∧ y.cycleHead = x.cycleHead := by
  rcases hw.read_cases hx with ⟨_, hs⟩ | ⟨S, hR, hn⟩ | ⟨S, _, hS, old, hold, hwo⟩
  · exact ⟨x, hs, rfl⟩
  · subst hR
    cases S with
    | nil =>
        have he := hn.det (.base rfl rfl)
        subst he
        exact ⟨ov, by simpa only [List.append_nil] using hr, hhead⟩
    | cons e S =>
        obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hn
        rw [← hc e] at hce
        exact ⟨x, hr.append (Read.cons_iff.mpr ⟨c, hce, hcs⟩), rfl⟩
  · exact ⟨old, hold, hwo.cycleHead_eq hS⟩

/-- Reads before a shape-preserving write survive it. -/
theorem Write.sameShape_read_fwd {src out ov nv x : Value} {P R : PathElems}
    (hr : Read src P ov) (hw : Write src P nv out)
    (hhead : ov.cycleHead = nv.cycleHead) (hc : ∀ e, ov.childAt e = nv.childAt e)
    (hx : Read src R x) : ∃ y, Read out R y ∧ y.cycleHead = x.cycleHead := by
  by_cases hPR : P <+: R
  · obtain ⟨S, rfl⟩ := hPR
    obtain ⟨m, hm, hms⟩ := hx.split
    have he := hm.det hr
    subst he
    cases S with
    | nil =>
        have he := hms.det (.base rfl rfl)
        subst he
        exact ⟨nv, by simpa only [List.append_nil] using hw.readback, hhead.symm⟩
    | cons e S =>
        obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hms
        rw [hc e] at hce
        exact ⟨x, hw.readback.append (Read.cons_iff.mpr ⟨c, hce, hcs⟩), rfl⟩
  · by_cases hRP : R <+: P
    · obtain ⟨S, rfl⟩ := hRP
      have hS : S ≠ [] := by
        rintro rfl
        exact hPR (by simp)
      obtain ⟨v₁, v₁', hv₁, hw₁, hw₀⟩ := Write.split hw
      have he := hv₁.det hx
      subst he
      exact ⟨v₁', hw₀.readback, (hw₁.cycleHead_eq hS).symm⟩
    · exact ⟨x, (hw.read_disjoint_value ⟨hPR, hRP⟩).mpr hx, rfl⟩

theorem EnvWrite.sameShape_read_back {Ω Ω' : Env} {π ρ : Path} {ov nv x : Value}
    (hr : EnvRead Ω π ov) (hw : EnvWrite Ω π nv Ω')
    (hhead : ov.cycleHead = nv.cycleHead) (hc : ∀ e, ov.childAt e = nv.childAt e)
    (hx : EnvRead Ω' ρ x) : ∃ y, EnvRead Ω ρ y ∧ y.cycleHead = x.cycleHead := by
  obtain ⟨hl, hrv⟩ := hr
  obtain ⟨hl', hwv, hΩ⟩ := hw
  rename_i v₀ v₁ v'
  have he : v₁ = v₀ := Option.some.inj (hl'.symm.trans hl)
  subst he hΩ
  obtain ⟨hlx, hrx⟩ := hx
  rename_i root
  by_cases hpos : π.pos = ρ.pos
  · rw [← hpos, Env.lookup_update_self hl] at hlx
    cases hlx
    obtain ⟨y, hy, hhy⟩ := hwv.sameShape_read_back hrv hhead hc hrx
    exact ⟨y, .base (hpos ▸ hl) hy, hhy⟩
  · rw [Env.lookup_update_ne hpos] at hlx
    exact ⟨x, .base hlx hrx, rfl⟩

theorem EnvWrite.sameShape_read_fwd {Ω Ω' : Env} {π ρ : Path} {ov nv x : Value}
    (hr : EnvRead Ω π ov) (hw : EnvWrite Ω π nv Ω')
    (hhead : ov.cycleHead = nv.cycleHead) (hc : ∀ e, ov.childAt e = nv.childAt e)
    (hx : EnvRead Ω ρ x) : ∃ y, EnvRead Ω' ρ y ∧ y.cycleHead = x.cycleHead := by
  obtain ⟨hl, hrv⟩ := hr
  obtain ⟨hl', hwv, hΩ⟩ := hw
  rename_i v₀ v₁ v'
  have he : v₁ = v₀ := Option.some.inj (hl'.symm.trans hl)
  subst he hΩ
  obtain ⟨hlx, hrx⟩ := hx
  rename_i root
  by_cases hpos : π.pos = ρ.pos
  · rw [← hpos, hl] at hlx
    cases hlx
    obtain ⟨y, hy, hhy⟩ := hwv.sameShape_read_fwd hrv hhead hc hrx
    exact ⟨y, .base (hpos ▸ Env.lookup_update_self hl) hy, hhy⟩
  · exact ⟨x, .base (by rw [Env.lookup_update_ne hpos]; exact hlx) hrx, rfl⟩

theorem Value.cycleHead_cml {y : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
    (h : y.cycleHead = some (0, ℓ, none, Α_c)) :
    ∃ vis α f ts, y = .cyclicMutLoan vis ℓ Α_c α f ts := by
  unfold Value.cycleHead at h
  split at h
  next vis ℓ' Α' α f ts =>
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨vis, α, f, ts, by rw [h.1, h.2]⟩
  next => simp at h
  next => simp at h
  next => simp at h
  next => simp at h

theorem Value.cycleHead_cmb {y : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
    (h : y.cycleHead = some (1, ℓ, none, Α_c)) :
    ∃ β p₀ p c₀ c v, y = .cyclicMutBorrow ℓ Α_c β p₀ p c₀ c v := by
  unfold Value.cycleHead at h
  split at h
  next => simp at h
  next ℓ' Α' β p₀ p c₀ c v =>
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨β, p₀, p, c₀, c, v, by rw [h.1, h.2]⟩
  next => simp at h
  next => simp at h
  next => simp at h

theorem Value.cycleHead_crb {y : Value} {ℓ : LoanId} {β₀ : Lifetime}
    {Α_c : BC.LftSet} (h : y.cycleHead = some (2, ℓ, some β₀, Α_c)) :
    ∃ β f₀ f p ts, y = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts := by
  unfold Value.cycleHead at h
  split at h
  next => simp at h
  next => simp at h
  next ℓ' Α' β₀' β f₀ f p ts =>
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨β, f₀, f, p, ts, by rw [h.1, h.2.1, h.2.2]⟩
  next => simp at h
  next => simp at h

theorem Value.cycleHead_crl {y : Value} {ℓ : LoanId} {β₀ : Lifetime}
    {Α_c : BC.LftSet} (h : y.cycleHead = some (3, ℓ, some β₀, Α_c)) :
    ∃ vis β f ts v, y = .cyclicResLoan vis ℓ Α_c β₀ β f ts v := by
  unfold Value.cycleHead at h
  split at h
  next => simp at h
  next => simp at h
  next => simp at h
  next vis ℓ' Α' β₀' β f ts v =>
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨vis, β, f, ts, v, by rw [h.1, h.2.1, h.2.2]⟩
  next => simp at h

theorem Value.ClosedCycles.write_sameShape {src out ov nv : Value} {P : PathElems}
    (h : src.ClosedCycles) (hr : Read src P ov) (hw : Write src P nv out)
    (hhead : ov.cycleHead = nv.cycleHead) (hc : ∀ e, ov.childAt e = nv.childAt e) :
    out.ClosedCycles := by
  constructor
  · intro Q vis ℓ Α_c α f ts hq
    obtain ⟨y, hy, hhy⟩ := hw.sameShape_read_back hr hhead hc hq
    obtain ⟨vis', α', f', ts', rfl⟩ := Value.cycleHead_cml hhy
    obtain ⟨Q_b, β, p₀, p, c₀, c, v_c, hb, hpre⟩ := h.1 hy
    obtain ⟨z, hz, hhz⟩ := hw.sameShape_read_fwd hr hhead hc hb
    obtain ⟨β', p'₀, p', c'₀, c', v', rfl⟩ := Value.cycleHead_cmb hhz
    exact ⟨Q_b, β', p'₀, p', c'₀, c', v', hz, hpre⟩
  · intro Q ℓ Α_c β₀ β f₀ f p ts hq
    obtain ⟨y, hy, hhy⟩ := hw.sameShape_read_back hr hhead hc hq
    obtain ⟨β', f₀', f', p', ts', rfl⟩ := Value.cycleHead_crb hhy
    obtain ⟨Q_l, vis, β_l, τ_l, τs_l, v_c, hl, hpre⟩ := h.2 hy
    obtain ⟨z, hz, hhz⟩ := hw.sameShape_read_fwd hr hhead hc hl
    obtain ⟨vis', β_l', τ_l', τs_l', v', rfl⟩ := Value.cycleHead_crl hhz
    exact ⟨Q_l, vis', β_l', τ_l', τs_l', v', hz, hpre⟩

theorem Env.CyclicResPairsUnderVar.write_sameShape {Ω Ω' : Env} {π : Path} {ov nv : Value}
    (h : Ω.CyclicResPairsUnderVar) (hr : EnvRead Ω π ov) (hw : EnvWrite Ω π nv Ω')
    (hhead : ov.cycleHead = nv.cycleHead) (hc : ∀ e, ov.childAt e = nv.childAt e) :
    Ω'.CyclicResPairsUnderVar := by
  intro π_l π_b vis ℓ Α_l Α_b β₀ β_l β_b τ_f_l τ_f_b₀ τ_f_b τ_p τ_s_l τ_s_b v_c hl hb
  obtain ⟨y, hy, hhy⟩ := hw.sameShape_read_back hr hhead hc hl
  obtain ⟨vis', β', f', ts', v', rfl⟩ := Value.cycleHead_crl hhy
  obtain ⟨z, hz, hhz⟩ := hw.sameShape_read_back hr hhead hc hb
  obtain ⟨β'', f₀'', f'', p'', ts'', rfl⟩ := Value.cycleHead_crb hhz
  exact h hy hz

theorem shrLoan_sameShape {vis : Bool} {ℓ : LoanId} {α α' : Option Lifetime} {v : Value} :
    (Value.shrLoan vis ℓ α v).cycleHead = (Value.shrLoan vis ℓ α' v).cycleHead ∧
      ∀ e, (Value.shrLoan vis ℓ α v).childAt e = (Value.shrLoan vis ℓ α' v).childAt e := by
  refine ⟨rfl, ?_⟩
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field i | ifThenElse => rfl

theorem EnvRead.var_payload_property {Ω : Env} {v : Value} {π : Path}
    {P : Value → Prop}
    (hp : ∀ {ρ name payload}, EnvRead Ω ρ (.var name payload) → P payload)
    (hr : EnvRead Ω π v) : ∀ payload ∈ Call.varPayloads v, P payload := by
  intro payload hm
  obtain ⟨name, Q, hi⟩ := Call.mem_payloads_read v hm
  exact hp (hr.append hi)

theorem EnvWrite.var_payload_property {Ω Ω' : Env} {new : Value} {π : Path}
    {P : Value → Prop}
    (hp : ∀ {ρ name payload}, EnvRead Ω ρ (.var name payload) → P payload)
    (hw : EnvWrite Ω π new Ω') (hn : PathElem.var ∉ π.projs)
    (hpnew : ∀ payload ∈ Call.varPayloads new, P payload) :
    ∀ {ρ name payload}, EnvRead Ω' ρ (.var name payload) → P payload := by
  intro ρ name payload hr
  have hm := hr.varPayloads_mem (by simp only [Call.varPayloads]; exact List.mem_cons_self ..)
  rcases hw.varPayload_mem_cases hn hm with ⟨p, hmem, hm⟩ | hm
  · obtain ⟨a, Q, hi⟩ := Call.mem_payloads_read p.2 hm
    obtain ⟨i, hk, he⟩ := List.mem_iff_getElem.mp hmem
    exact hp (EnvRead.base (π := ⟨i, Q⟩)
      (by simp only [Env.lookup, List.getElem?_eq_getElem hk, he, Option.map_some]) hi)
  · exact hpnew payload hm

theorem Env.var_payload_property_of_lookup {Ω Ω' : Env} {P : Value → Prop}
    (hp : ∀ {π name payload}, EnvRead Ω π (.var name payload) → P payload)
    (he : ∀ i, Option.Rel (fun v w => Call.varPayloads v = Call.varPayloads w)
      (Ω.lookup i) (Ω'.lookup i)) :
    ∀ {π name payload}, EnvRead Ω' π (.var name payload) → P payload := by
  intro π name payload hr
  cases hr with
  | base hl hi =>
      have hh := he π.pos
      rw [hl] at hh
      cases hs : Ω.lookup π.pos with
      | none => rw [hs] at hh; cases hh
      | some v =>
          rw [hs] at hh
          cases hh with
          | some hh =>
              have hm := Call.read_var_mem_payloads hi
              rw [← hh] at hm
              obtain ⟨a, Q, hq⟩ := Call.mem_payloads_read v hm
              exact hp (EnvRead.base (π := ⟨π.pos, Q⟩) hs hq)

private theorem Write.var_cons_inv {name : String} {payload n out : Value} {R : PathElems}
    (h : Write (.var name payload) (.var :: R) n out) :
    ∃ payload', out = .var name payload' ∧ Write payload R n payload' := by
  cases h with
  | base hP => cases hP
  | var hv hp ho hi =>
      cases hv
      cases hp
      exact ⟨_, ho, hi⟩
  | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | bot hv | deadMutBorrow hv | deadShrBorrow hv
  | shrLoan hv
  | activatedResBorrow hv | resLoan hv | activatedResLoan hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv

/-- Ending the lifetime of a shared loan preserves any payload property that is stable
    under ending the lifetime of a *hidden* shared loan: a visible loan with a non-frozen
    lifetime cannot sit below a variable wrapper, while a hidden one may (`Value.Frozen`
    exempts hidden loans). The frozen lifetimes are read in any context `Γf` that freezes every
    value under a variable wrapper (`hvarF`). -/
theorem EnvWrite.var_payload_property_shrLoanEnd_of_underVar
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γf : BC.LftCtx} {Ω Ω' : Env} {ad : Bool}
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    {P : Value → Prop}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hvarF : ∀ {π : Path} {v : Value}, EnvRead Ω π v → PathElem.var ∈ π.projs → v.Frozen Γf)
    (hp : ∀ {ρ name payload}, EnvRead Ω ρ (.var name payload) → P payload)
    (hstable : ∀ {v v' : Value} {Q : PathElems} {ℓ : LoanId} {α : Option Lifetime}
      {w : Value}, P v → Read v Q (.shrLoan false ℓ α w) →
      Write v Q (.shrLoan false ℓ none w) v' → P v')
    (hnf : ¬ BC.LftFrozenOpt Γf α)
    (hr : EnvRead Ω π (.shrLoan vis ℓ α w))
    (hw : EnvWrite Ω π (.shrLoan vis ℓ none w) Ω') :
    ∀ {ρ name payload}, EnvRead Ω' ρ (.var name payload) → P payload := by
  by_cases hvar : PathElem.var ∈ π.projs
  · have hf := hvarF hr hvar
    have hvis : vis = false := hf.1.resolve_right hnf
    subst hvis
    obtain ⟨pos, projs⟩ := π
    cases hr with
    | base hl hi =>
        obtain ⟨Q, R, name, payload, hq, hs, he⟩ := hi.var_ancestor hvar
        simp only at he
        subst he
        obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := EnvWrite.split hw
        have hvr : EnvRead Ω ⟨pos, Q⟩ (.var name payload) := .base hl hq
        have hv₁ := EnvRead.det hr₁ hvr
        subst hv₁
        obtain ⟨payload', rfl, hwi⟩ := Write.var_cons_inv hw₁
        have hnoQ : PathElem.var ∉ Q := hwf.no_nested_var hvr
        have hnoR : PathElem.var ∉ R := by
          intro hm
          obtain ⟨Q', R', n', p', hq', _, _⟩ := hs.var_ancestor hm
          apply hwf.no_nested_var (EnvRead.append hvr (.var rfl rfl hq'))
          simp
        have hempty : Call.varPayloads payload = [] :=
          hwf.no_varPayloads_of_underVar (π := ⟨pos, Q ++ [.var]⟩)
            (EnvRead.append hvr (.var rfl rfl (.base rfl rfl))) (by simp)
        have heq : Call.varPayloads payload' = Call.varPayloads payload :=
          Write.varPayloads_eq_of_no_var hs hwi hnoR (by simp only [Call.varPayloads])
        apply hw₀.var_payload_property hp hnoQ
        intro x hx
        simp only [Call.varPayloads, List.mem_cons, heq, hempty, List.not_mem_nil,
          or_false] at hx
        subst hx
        exact hstable (hp hvr) hs hwi
  · exact hw.var_payload_property hp hvar
      (by simpa only [Call.varPayloads] using hr.var_payload_property hp)

/-- `EnvWrite.var_payload_property_shrLoanEnd_of_underVar` with the frozen lifetimes read in
    `Env.hctx Γ Ω`. -/
theorem EnvWrite.var_payload_property_shrLoanEnd_hctx
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {ad : Bool}
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    {P : Value → Prop}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hp : ∀ {ρ name payload}, EnvRead Ω ρ (.var name payload) → P payload)
    (hstable : ∀ {v v' : Value} {Q : PathElems} {ℓ : LoanId} {α : Option Lifetime}
      {w : Value}, P v → Read v Q (.shrLoan false ℓ α w) →
      Write v Q (.shrLoan false ℓ none w) v' → P v')
    (hnf : ¬ BC.LftFrozenOpt (Env.hctx Γ Ω) α)
    (hr : EnvRead Ω π (.shrLoan vis ℓ α w))
    (hw : EnvWrite Ω π (.shrLoan vis ℓ none w) Ω') :
    ∀ {ρ name payload}, EnvRead Ω' ρ (.var name payload) → P payload :=
  hw.var_payload_property_shrLoanEnd_of_underVar hwf
    (fun hr hm => hwf.envRead_frozen_hctx_of_underVar hr hm) hp hstable hnf hr

/-- `EnvWrite.var_payload_property_shrLoanEnd_of_underVar` for a lifetime not frozen in `Γ`, by
    `var_frozen(Γ, Ω)`. -/
theorem EnvWrite.var_payload_property_shrLoanEnd_of_varFrozen
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {ad : Bool}
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    {P : Value → Prop}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hp : ∀ {ρ name payload}, EnvRead Ω ρ (.var name payload) → P payload)
    (hstable : ∀ {v v' : Value} {Q : PathElems} {ℓ : LoanId} {α : Option Lifetime}
      {w : Value}, P v → Read v Q (.shrLoan false ℓ α w) →
      Write v Q (.shrLoan false ℓ none w) v' → P v')
    (hnf : ¬ BC.LftFrozenOpt Γ α)
    (hr : EnvRead Ω π (.shrLoan vis ℓ α w))
    (hw : EnvWrite Ω π (.shrLoan vis ℓ none w) Ω') :
    ∀ {ρ name payload}, EnvRead Ω' ρ (.var name payload) → P payload :=
  hw.var_payload_property_shrLoanEnd_of_underVar hwf (fun hr hm => hvf.envRead_frozen_of_underVar hr hm)
    hp hstable hnf hr

end BorrowCheck.LLBCA

end
