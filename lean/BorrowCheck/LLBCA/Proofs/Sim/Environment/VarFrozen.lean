module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SameShapeWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.MutablePaths
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynKit354
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynKit367B

/-!
# Preservation of `var_frozen` (the V library)

`var_frozen(Γ, Ω)` (`Env.VarPayloadsFrozen`) says that the payloads of the type-variable values of
`Ω` are frozen in the stored `Γ`. No rule creates a `.var`; the steps move, copy, wrap, write or
rename values, so the payloads of the target are payloads of the source (or of values whose
payloads are frozen), and the frozen lifetimes only grow. This file gives the transports.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `var_frozen` in its payload form: every variable payload of a binding is frozen. -/
theorem Env.VarPayloadsFrozen.payload {Γ : LftCtx} {Ω : Env} (h : Env.VarPayloadsFrozen Γ Ω)
    {p : BC.Binder × Value} (hp : p ∈ Ω.bindings) {w : Value} (hw : w ∈ Call.varPayloads p.2) :
    w.Frozen Γ := by
  obtain ⟨name, P, hr⟩ := Call.mem_payloads_read p.2 hw
  exact h p hp hr

/-- `var_frozen` from its payload form. -/
theorem Env.VarPayloadsFrozen.of_payloads {Γ : LftCtx} {Ω : Env}
    (h : ∀ p ∈ Ω.bindings, ∀ w ∈ Call.varPayloads p.2, w.Frozen Γ) :
    Env.VarPayloadsFrozen Γ Ω :=
  fun b hb _ _ _ hr => h b hb _ (Call.read_var_mem_payloads hr)

/-- The variable payloads of a value read in a `var_frozen` environment are frozen. -/
theorem Env.VarPayloadsFrozen.read {Γ : LftCtx} {Ω : Env} (h : Env.VarPayloadsFrozen Γ Ω)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) : ∀ w ∈ Call.varPayloads v, w.Frozen Γ := by
  intro w hw
  obtain ⟨p, hp, hm⟩ := hr.varPayloads_mem hw
  exact h.payload hp hm

/-- `var_frozen` at a read variable value. -/
theorem Env.VarPayloadsFrozen.payload' {Γ : LftCtx} {Ω : Env} (h : Env.VarPayloadsFrozen Γ Ω)
    {π : Path} {name : String} {w : Value} (hr : EnvRead Ω π (.var name w)) : w.Frozen Γ :=
  h.read hr w (by simp [Call.varPayloads])

/-- `var_frozen` from its `EnvRead` form. -/
theorem Env.VarPayloadsFrozen.of_read {Γ : LftCtx} {Ω : Env}
    (h : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.Frozen Γ) :
    Env.VarPayloadsFrozen Γ Ω := fun b hb _ _ _ hr => by
  obtain ⟨i, hi⟩ := Env.envRead_of_mem_bindings hb hr
  exact h hi

/-- **Transport of `var_frozen`**: the variable payloads of the target are payloads of the
    source, and the frozen lifetimes only grow. -/
theorem Env.VarPayloadsFrozen.transport {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : Env.VarPayloadsFrozen Γ Ω) (hfr : Γ.frozen ⊆ Γ'.frozen)
    (hsub : ∀ p' ∈ Ω'.bindings, ∀ w ∈ Call.varPayloads p'.2,
      ∃ p ∈ Ω.bindings, w ∈ Call.varPayloads p.2) :
    Env.VarPayloadsFrozen Γ' Ω' :=
  Env.VarPayloadsFrozen.of_payloads fun p' hp' w hw =>
    let ⟨_, hp, hm⟩ := hsub p' hp' w hw
    (h.payload hp hm).mono hfr

/-- A mutable path never enters a variable payload. -/
theorem MutRead.var_not_mem {v v' : Value} {P : PathElems} (h : MutRead v P v') :
    PathElem.var ∉ P := by
  induction h with
  | base hP => simp [hP]
  | derefBox _ hP _ ih | derefMutBorrow _ hP _ ih | fakeMutLoan _ hP _ ih
  | resLoan _ hP _ ih | virtualBottom _ hP _ ih => simp [hP, ih]
  | fieldTuple _ _ hP _ ih | fieldAdt _ _ hP _ ih => simp [hP, ih]

/-- `var_frozen` only reads the variable payloads of the bindings. -/
theorem Env.VarPayloadsFrozen.of_payloads_eq {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.VarPayloadsFrozen Γ Ω)
    (he : Ω'.bindings.map (fun p => Call.varPayloads p.2) =
      Ω.bindings.map (fun p => Call.varPayloads p.2)) :
    Env.VarPayloadsFrozen Γ Ω' :=
  h.transport subset_rfl fun p' hp' w hw => by
    have : Call.varPayloads p'.2 ∈ Ω.bindings.map (fun p => Call.varPayloads p.2) :=
      he ▸ List.mem_map.mpr ⟨p', hp', rfl⟩
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp this
    exact ⟨p, hp, hpe ▸ hw⟩

/-- **A write** outside the variable payloads keeps `var_frozen` when the written value's
    payloads are frozen. -/
theorem Env.VarPayloadsFrozen.write {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {nv : Value}
    (h : Env.VarPayloadsFrozen Γ Ω) (hw : EnvWrite Ω π nv Ω') (hn : PathElem.var ∉ π.projs)
    (hnv : ∀ w ∈ Call.varPayloads nv, w.Frozen Γ) : Env.VarPayloadsFrozen Γ Ω' :=
  Env.VarPayloadsFrozen.of_read (hw.var_payload_property (fun hr => h.payload' hr) hn hnv)

/-- **Replacing a binding** by a value whose variable payloads are among the old value's keeps
    `var_frozen` (e.g. a subtype, `Call.subtype_varPayloads`). -/
theorem Env.VarPayloadsFrozen.update {Γ : LftCtx} {Ω : Env} {i : Nat} {old out : Value}
    (h : Env.VarPayloadsFrozen Γ Ω) (hl : Ω.lookup i = some old)
    (hsub : ∀ w ∈ Call.varPayloads out, w ∈ Call.varPayloads old) :
    Env.VarPayloadsFrozen Γ (Ω.update i out) :=
  h.write (π := ⟨i, []⟩) (.base hl (.base rfl rfl) rfl) (by simp)
    fun w hw => h.read (π := ⟨i, []⟩) (.base hl (.base rfl rfl)) w (hsub w hw)

private theorem Write.var_cons_inv' {name : String} {payload n out : Value} {R : PathElems}
    (h : Write (.var name payload) (.var :: R) n out) :
    ∃ payload', out = .var name payload' ∧ Write payload R n payload' := by
  cases h with
  | base hP => cases hP
  | var hv hp ho hi =>
      cases hv
      cases hp
      exact ⟨_, ho, hi⟩
  | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | bot hv | deadMutBorrow hv | deadShrBorrow hv | shrLoan hv
  | activatedResBorrow hv | resLoan hv | activatedResLoan hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv | ifThenElse hv | fieldVariants hv => cases hv

/-- **A write anywhere**, possibly under a type variable, keeps `var_frozen` when the written
    value has the variable payloads of the overwritten one and the step it makes inside a frozen
    payload keeps it frozen (`hstable`; e.g. wrapping in a *hidden* shared loan, which
    `Value.Frozen` exempts). Under a type variable nothing more is a variable payload
    (`Env.WellFormed.no_nested_var`). -/
theorem Env.VarPayloadsFrozen.write_stable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γw : LftCtx}
    {ad : Bool} {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Env.VarPayloadsFrozen Γ Ω) (hwf : Env.WellFormed D Δ Γw Ω ad)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hpay : Call.varPayloads new = Call.varPayloads old)
    (hstable : ∀ {v v' : Value} {Q : PathElems}, v.Frozen Γ → Read v Q old →
      Write v Q new v' → v'.Frozen Γ) :
    Env.VarPayloadsFrozen Γ Ω' := by
  by_cases hvar : PathElem.var ∈ π.projs
  · obtain ⟨pos, projs⟩ := π
    cases hr with
    | base hl hi =>
        obtain ⟨Q, R, name, payload, hq, hs, he⟩ := hi.var_ancestor hvar
        simp only at he
        subst he
        obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := EnvWrite.split hw
        have hvr : EnvRead Ω ⟨pos, Q⟩ (.var name payload) := .base hl hq
        have hv₁ := EnvRead.det hr₁ hvr
        subst hv₁
        obtain ⟨payload', rfl, hwi⟩ := Write.var_cons_inv' hw₁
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
          Write.varPayloads_eq_of_no_var hs hwi hnoR hpay
        refine h.write hw₀ hnoQ fun x hx => ?_
        simp only [Call.varPayloads, List.mem_cons, heq, hempty, List.not_mem_nil,
          or_false] at hx
        subst hx
        exact hstable (h.payload' hvr) hs hwi
  · exact h.write hw hvar fun w hw' => h.read hr w (hpay ▸ hw')

/-- Pushing a value whose variable payloads are frozen keeps `var_frozen`. -/
theorem Env.VarPayloadsFrozen.consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.VarPayloadsFrozen Γ Ω) (hv : ∀ w ∈ Call.varPayloads v, w.Frozen Γ) :
    Env.VarPayloadsFrozen Γ (Env.consAnon v Ω) :=
  Env.VarPayloadsFrozen.of_payloads fun p hp w hw => by
    rw [Env.bindings_consAnon] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hv w hw
    · exact h.payload hp hw

/-- Popping the top anonymous value keeps `var_frozen`. -/
theorem Env.VarPayloadsFrozen.of_consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.VarPayloadsFrozen Γ (Env.consAnon v Ω)) : Env.VarPayloadsFrozen Γ Ω :=
  fun b hb => h b (by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hb)

/-- The variable payloads of the top anonymous value of a `var_frozen` environment are frozen. -/
theorem Env.VarPayloadsFrozen.top {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.VarPayloadsFrozen Γ (Env.consAnon v Ω)) : ∀ w ∈ Call.varPayloads v, w.Frozen Γ :=
  fun _ hw => h.payload (p := (.anon, v)) (by simp) hw

/-- Pushing values whose variable payloads are frozen keeps `var_frozen`. -/
theorem Env.VarPayloadsFrozen.consAnonList {Γ : LftCtx} {Ω : Env} {vs : List Value}
    (h : Env.VarPayloadsFrozen Γ Ω) (hv : ∀ v ∈ vs, ∀ w ∈ Call.varPayloads v, w.Frozen Γ) :
    Env.VarPayloadsFrozen Γ (Env.consAnonList vs Ω) :=
  Env.VarPayloadsFrozen.of_payloads fun p hp w hw => by
    rw [Env.bindings_consAnonList, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hp
      exact hv v hv' w hw
    · exact h.payload hp hw

/-- The bottom environment of a `var_frozen` stack is `var_frozen`. -/
theorem Env.VarPayloadsFrozen.of_consAnonList {Γ : LftCtx} {Ω : Env} {vs : List Value}
    (h : Env.VarPayloadsFrozen Γ (Env.consAnonList vs Ω)) : Env.VarPayloadsFrozen Γ Ω :=
  fun b hb => h b (by rw [Env.bindings_consAnonList]; exact List.mem_append_right _ hb)

/-- The variable payloads of a held value of a `var_frozen` stack are frozen. -/
theorem Env.VarPayloadsFrozen.held {Γ : LftCtx} {Ω : Env} {vs : List Value}
    (h : Env.VarPayloadsFrozen Γ (Env.consAnonList vs Ω)) :
    ∀ v ∈ vs, ∀ w ∈ Call.varPayloads v, w.Frozen Γ :=
  fun v hv _ hw => h.payload (p := (.anon, v))
    (by rw [Env.bindings_consAnonList]; exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
    hw

/-- `Env.SimInvariant.PreFlip.toSim` with `var_frozen` and the whole invariant kit `Env.SimKitH`
    supplied (route (K), R27.26 §4): no header-relative kit. The stored landing clauses `hlo`,
    `hplo` default to the bridge (round m127I: formerly the old kits `hhl`, `hp3`, `hpl`; the
    twin with no default is `Env.SimInvariant.PreFlip.toSimHO_m90I`). -/
theorem Env.SimInvariant.PreFlip.toSimH {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant.PreFlip D Δ Γ held Ω)
    (hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω)) (hkh : Env.SimKitH D Δ Γ held Ω)
    (hhh : Env.HeldHiddenWf held Ω := by exact BorrowCheck.LLBCA.Env.HeldHiddenWf.nil _)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω))
    (hks : Env.SimKitKS D Δ Γ held Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω))
    (hrb : Env.RbHiddenEq (Env.consAnonList held Ω))
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList held Ω))
    (hhpin2V : Env.HeldHiddenPinned2V Γ held Ω := by
      exact BorrowCheck.LLBCA.Env.HeldHiddenPinned2V.nil _ _) :
    Env.SimInvariant D Δ Γ held Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinned, h.pinnedLinks,
    h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained, hvf, h.hiddenPinned2,
    h.anchorsAcyclic, h.frozenKillSteps2, hkh.pmbAnchorsHidden, hkh.phiFoldExists,
    hkh.outerProtForms, h.frozenKillSteps2.toH, hhh, hplo, hlo,
    hks.outerProtKillForms, hks.fksViewKillProt, hks.outerProtKillFormsH, ⟨⟩, ⟨⟩,
    hfva, hou, hnf, hmb, hrb, h.upWf, hpin2V, hhpin2V⟩

/-- **`Env.SimInvariant.PreFlip.toSimH` with the stored landing clauses supplied** (round m90I):
    the clauses of the frames below the current one (`hlo`, `hplo`) instead of the old landing kits
    `Env.SimKitP3` / `Env.SimKitPL` (the current-frame clauses are not stored, LL-HS/EC). -/
theorem Env.SimInvariant.PreFlip.toSimHO_m90I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant.PreFlip D Δ Γ held Ω)
    (hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω)) (hkh : Env.SimKitH D Δ Γ held Ω)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω))
    (hhh : Env.HeldHiddenWf held Ω := by exact BorrowCheck.LLBCA.Env.HeldHiddenWf.nil _)
    (hks : Env.SimKitKS D Δ Γ held Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω))
    (hrb : Env.RbHiddenEq (Env.consAnonList held Ω))
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList held Ω))
    (hhpin2V : Env.HeldHiddenPinned2V Γ held Ω := by
      exact BorrowCheck.LLBCA.Env.HeldHiddenPinned2V.nil _ _) :
    Env.SimInvariant D Δ Γ held Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinned, h.pinnedLinks,
    h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained, hvf, h.hiddenPinned2,
    h.anchorsAcyclic, h.frozenKillSteps2, hkh.pmbAnchorsHidden, hkh.phiFoldExists,
    hkh.outerProtForms, h.frozenKillSteps2.toH, hhh, hplo, hlo,
    hks.outerProtKillForms, hks.fksViewKillProt, hks.outerProtKillFormsH, ⟨⟩, ⟨⟩, hfva, hou, hnf,
    hmb, hrb, h.upWf, hpin2V, hhpin2V⟩

/-- `Env.SimInvariant.PreFlip.toSimHO_m90I` with the conjuncts `hk` (`Env.SimKitB`) and the E2
    family of the kit `hkh` (the stored-clause twin of `Env.SimInvariant.PreFlip.toSimB`). -/
theorem Env.SimInvariant.PreFlip.toSimBO_m90I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant.PreFlip D Δ Γ held Ω)
    (hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω))
    (hk : Env.SimKitB D Δ Γ (Env.consAnonList held Ω)) (hkh : Env.SimKitH D Δ Γ held Ω)
    (hhh : Env.HeldHiddenWf held Ω)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω))
    (hks : Env.SimKitKS D Δ Γ held Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω))
    (hrb : Env.RbHiddenEq (Env.consAnonList held Ω))
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList held Ω))
    (hhpin2V : Env.HeldHiddenPinned2V Γ held Ω := by
      exact BorrowCheck.LLBCA.Env.HeldHiddenPinned2V.nil _ _) :
    Env.SimInvariant D Δ Γ held Ω :=
  h.toSimHO_m90I hvf ⟨hk.pmbAnchorsHidden, hk.phiFoldExists, hkh.outerProtForms⟩ hlo hplo hhh
    hks hfva (hou := hou) (hnf := hnf) (hmb := hmb) (hrb := hrb)
    (hpin2V := hpin2V) (hhpin2V := hhpin2V)

/-- The two stored conjuncts `Env.SimKitB` of a `sim_inv` state (no bridge). -/
theorem Env.SimInvariant.kitB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) : Env.SimKitB D Δ Γ (Env.consAnonList held Ω) :=
  ⟨h.pmbAnchorsHidden, h.phiFoldExists⟩

/-- A `sim_inv` state is one without its P3D and outer kill-step fields (`Env.SimInvariant.toNoP3`),
    so lemmas reading only the common fields take `Env.SimInvariantNoP3`. -/
instance {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value} {Ω : Env} :
    Coe (Env.SimInvariant D Δ Γ held Ω) (Env.SimInvariantNoP3 D Δ Γ held Ω) :=
  ⟨Env.SimInvariant.toNoP3⟩

/-- The two stored conjuncts `Env.SimKitB` of a `sim_inv` state without its P3D fields. -/
theorem Env.SimInvariantNoP3.kitB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariantNoP3 D Δ Γ held Ω) :
    Env.SimKitB D Δ Γ (Env.consAnonList held Ω) :=
  ⟨h.pmbAnchorsHidden, h.phiFoldExists⟩

/-- `Env.SimInvariant.PreFlip.toSimO` without the P3D and outer kill-step fields: no bridge. -/
theorem Env.SimInvariant.PreFlip.toNoP3O {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant.PreFlip D Δ Γ held Ω)
    (hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω))
    (hk : Env.SimKitB D Δ Γ (Env.consAnonList held Ω))
    (hdo : Env.OuterProtForms D Δ Γ (Env.consAnonList held Ω))
    (hhh : Env.HeldHiddenWf held Ω := by exact BorrowCheck.LLBCA.Env.HeldHiddenWf.nil _)
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList held Ω))
    (hhpin2V : Env.HeldHiddenPinned2V Γ held Ω := by
      exact BorrowCheck.LLBCA.Env.HeldHiddenPinned2V.nil _ _) :
    Env.SimInvariantNoP3 D Δ Γ held Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinned, h.pinnedLinks,
    h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained, hvf, h.hiddenPinned2,
    h.anchorsAcyclic, h.frozenKillSteps2, hk.pmbAnchorsHidden, hk.phiFoldExists, hdo,
    h.frozenKillSteps2.toH, hhh, h.upWf, hpin2V, hhpin2V⟩

/-- The two conjuncts `Env.SimKitB` of a kit. -/
theorem Env.SimKitH.toB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} (h : Env.SimKitH D Δ Γ held Ω) : Env.SimKitB D Δ Γ (Env.consAnonList held Ω) :=
  ⟨h.pmbAnchorsHidden, h.phiFoldExists⟩

/-- The kit from the two conjuncts `Env.SimKitB` and the E2 family of a kit `ke`. -/
theorem Env.SimKitB.withE2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} (h : Env.SimKitB D Δ Γ (Env.consAnonList held Ω)) (ke : Env.SimKitH D Δ Γ held Ω) :
    Env.SimKitH D Δ Γ held Ω :=
  ⟨h.pmbAnchorsHidden, h.phiFoldExists, ke.outerProtForms⟩

/-- `Env.SimInvariant.PreFlip.toSimH` with the conjuncts `hk` (`Env.SimKitB`) and the E2 family of
    the kit `hkh`. -/
theorem Env.SimInvariant.PreFlip.toSimB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant.PreFlip D Δ Γ held Ω)
    (hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω))
    (hk : Env.SimKitB D Δ Γ (Env.consAnonList held Ω))
    (hkh : Env.SimKitH D Δ Γ held Ω)
    (hhh : Env.HeldHiddenWf held Ω := by exact BorrowCheck.LLBCA.Env.HeldHiddenWf.nil _)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω))
    (hks : Env.SimKitKS D Δ Γ held Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω))
    (hrb : Env.RbHiddenEq (Env.consAnonList held Ω))
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList held Ω))
    (hhpin2V : Env.HeldHiddenPinned2V Γ held Ω := by
      exact BorrowCheck.LLBCA.Env.HeldHiddenPinned2V.nil _ _) :
    Env.SimInvariant D Δ Γ held Ω :=
  h.toSimH hvf (hk.withE2 hkh) hhh (hlo := hlo) (hplo := hplo) (hks := hks) (hfva := hfva)
    (hou := hou) (hnf := hnf) (hmb := hmb) (hrb := hrb) (hpin2V := hpin2V) (hhpin2V := hhpin2V)

/-- `Env.SimInvariant.PreFlip.toSimB` with the conjuncts `hk` (`Env.SimKitB`) and the kit's field
    `outer_prot_forms` (`hdo`; from `dead_forms_outer` by `Env.OuterProtForms.of_deadFormsOuter`). -/
theorem Env.SimInvariant.PreFlip.toSimO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant.PreFlip D Δ Γ held Ω)
    (hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω))
    (hk : Env.SimKitB D Δ Γ (Env.consAnonList held Ω))
    (hdo : Env.OuterProtForms D Δ Γ (Env.consAnonList held Ω))
    (hhh : Env.HeldHiddenWf held Ω := by exact BorrowCheck.LLBCA.Env.HeldHiddenWf.nil _)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω))
    (hks : Env.SimKitKS D Δ Γ held Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω))
    (hrb : Env.RbHiddenEq (Env.consAnonList held Ω))
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList held Ω))
    (hhpin2V : Env.HeldHiddenPinned2V Γ held Ω := by
      exact BorrowCheck.LLBCA.Env.HeldHiddenPinned2V.nil _ _) :
    Env.SimInvariant D Δ Γ held Ω :=
  h.toSimH hvf ⟨hk.pmbAnchorsHidden, hk.phiFoldExists, hdo⟩ hhh (hlo := hlo) (hplo := hplo)
    (hks := hks) (hfva := hfva)
    (hou := hou) (hnf := hnf) (hmb := hmb) (hrb := hrb) (hpin2V := hpin2V) (hhpin2V := hhpin2V)

/-- `Env.SimInvariant.PreFlip.toSimO` with the stored landing clauses supplied (round m98I): the
    conjuncts `hk` (`Env.SimKitB`), the kit's field `outer_prot_forms` (`hdo`) and the clauses of the
    frames below the current one (`hlo`, `hplo`) instead of the old landing kits. -/
theorem Env.SimInvariant.PreFlip.toSimOO_m98I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant.PreFlip D Δ Γ held Ω)
    (hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω))
    (hk : Env.SimKitB D Δ Γ (Env.consAnonList held Ω))
    (hdo : Env.OuterProtForms D Δ Γ (Env.consAnonList held Ω))
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω))
    (hhh : Env.HeldHiddenWf held Ω := by exact BorrowCheck.LLBCA.Env.HeldHiddenWf.nil _)
    (hks : Env.SimKitKS D Δ Γ held Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω))
    (hrb : Env.RbHiddenEq (Env.consAnonList held Ω))
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList held Ω))
    (hhpin2V : Env.HeldHiddenPinned2V Γ held Ω := by
      exact BorrowCheck.LLBCA.Env.HeldHiddenPinned2V.nil _ _) :
    Env.SimInvariant D Δ Γ held Ω :=
  h.toSimHO_m90I hvf ⟨hk.pmbAnchorsHidden, hk.phiFoldExists, hdo⟩ hlo hplo hhh hks hfva
    (hou := hou) (hnf := hnf) (hmb := hmb) (hrb := hrb) (hpin2V := hpin2V) (hhpin2V := hhpin2V)

/-- `Env.SimInvariant.Base.toSimH` with the conjuncts `hk` (`Env.SimKitB`) and the E2 family of `hkh`. -/
theorem Env.SimInvariant.Base.toSimB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant.Base D Δ Γ held Ω)
    (hk : Env.SimKitB D Δ Γ (Env.consAnonList held Ω))
    (hkh : Env.SimKitH D Δ Γ held Ω)
    (hhh : Env.HeldHiddenWf held Ω := by exact BorrowCheck.LLBCA.Env.HeldHiddenWf.nil _)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω))
    (hks : Env.SimKitKS D Δ Γ held Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    /- round m394B (route W of `reports/bc3-wI-m393.md`): `hnf` / `hmb` are AUTO-params, their
       tactic runs at the call site (the owner's `BorrowCheck.Sim.wrapper_llbca_inv`, this builder's
       only caller), where the environment has no binding outside the current frame and both
       clauses are vacuous (`decide` on the binding counts); no temporary row is read. -/
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω) := by
      exact BorrowCheck.LLBCA.Env.OuterNFSyn_m349I.of_noOuter_m393I (by decide))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω) := by
      exact BorrowCheck.LLBCA.Env.OuterMbSyn_m353I.of_noOuter_m367B (by decide))
    /- round m418B: `hrb` (`rb_hidden_eq`) is an AUTO-param too: at the wrapper no value hides a
       lifetime, so the conjunct is vacuous (`decide` on the hidden list). -/
    (hrb : Env.RbHiddenEq (Env.consAnonList held Ω) := by
      exact BorrowCheck.LLBCA.Env.RbHiddenEq.of_hidden_nil (by decide))
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList held Ω) := by
      exact BorrowCheck.LLBCA.Env.CurHiddenPinned2V.of_hidden_nil (by decide))
    (hhpin2V : Env.HeldHiddenPinned2V Γ held Ω := by
      exact BorrowCheck.LLBCA.Env.HeldHiddenPinned2V.nil _ _) :
    Env.SimInvariant D Δ Γ held Ω :=
  h.toSimH (hk.withE2 hkh) hhh (hlo := hlo) (hplo := hplo) (hks := hks) (hfva := hfva)
    (hou := hou) (hnf := hnf) (hmb := hmb) (hrb := hrb) (hpin2V := hpin2V) (hhpin2V := hhpin2V)

/-- **`Env.SimInvariant.Base.toSimH` with the stored landing clauses supplied** (round m98I): the
    clauses of the frames below the current one (`hlo`, `hplo`) instead of the old landing kits
    (the current-frame and held clauses are not stored, LL-HS/EC). -/
theorem Env.SimInvariant.Base.toSimHO_m98I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant.Base D Δ Γ held Ω)
    (hkh : Env.SimKitH D Δ Γ held Ω)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω))
    (hhh : Env.HeldHiddenWf held Ω := by exact BorrowCheck.LLBCA.Env.HeldHiddenWf.nil _)
    (hks : Env.SimKitKS D Δ Γ held Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω))
    (hrb : Env.RbHiddenEq (Env.consAnonList held Ω))
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList held Ω))
    (hhpin2V : Env.HeldHiddenPinned2V Γ held Ω := by
      exact BorrowCheck.LLBCA.Env.HeldHiddenPinned2V.nil _ _) :
    Env.SimInvariant D Δ Γ held Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinned, h.pinnedLinks,
    h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.hiddenPinned2,
    h.anchorsAcyclic, h.frozenKillSteps2, hkh.pmbAnchorsHidden, hkh.phiFoldExists,
    hkh.outerProtForms, h.frozenKillSteps2.toH, hhh, hplo, hlo,
    hks.outerProtKillForms, hks.fksViewKillProt, hks.outerProtKillFormsH, ⟨⟩, ⟨⟩, hfva, hou, hnf,
    hmb, hrb, h.upWf, hpin2V, hhpin2V⟩

/-- `Env.SimInvariant.Base.toSimHO_m98I` with the conjuncts `hk` (`Env.SimKitB`) and the E2 family
    of `hkh` (the stored-clause twin of `Env.SimInvariant.Base.toSimB`). -/
theorem Env.SimInvariant.Base.toSimBO_m98I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant.Base D Δ Γ held Ω)
    (hk : Env.SimKitB D Δ Γ (Env.consAnonList held Ω))
    (hkh : Env.SimKitH D Δ Γ held Ω)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω))
    (hhh : Env.HeldHiddenWf held Ω := by exact BorrowCheck.LLBCA.Env.HeldHiddenWf.nil _)
    (hks : Env.SimKitKS D Δ Γ held Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω))
    (hrb : Env.RbHiddenEq (Env.consAnonList held Ω))
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList held Ω))
    (hhpin2V : Env.HeldHiddenPinned2V Γ held Ω := by
      exact BorrowCheck.LLBCA.Env.HeldHiddenPinned2V.nil _ _) :
    Env.SimInvariant D Δ Γ held Ω :=
  h.toSimHO_m98I (hk.withE2 hkh) hlo hplo hhh hks hfva
    (hou := hou) (hnf := hnf) (hmb := hmb) (hrb := hrb) (hpin2V := hpin2V) (hhpin2V := hhpin2V)

end BorrowCheck.LLBCA

end
