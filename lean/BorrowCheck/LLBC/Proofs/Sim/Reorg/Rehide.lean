module

public import BorrowCheck.LLBCA.Hidden
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBC.Proofs.Sim.Translation.Erasure
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Preservation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Relocation
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LocalCycles

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Replacing hidden lists is invisible to BC and LLBC

`Ω ≈^Y_hidden Ω'` (`Env.Rehide`) only changes hidden lists, shortens retained lists and wraps
values in ghost holders, none of which BC images or LLBC conversions observe. -/

/-- Replacing hidden lists keeps the BC image. -/
theorem Value.Rehide.toBC_eq {Y : Finset Lifetime} {typed : Bool} {v v' : Value}
    (h : Value.Rehide Y typed v v') : v'.toBC = v.toBC := by
  induction h with
  | refl hv => subst hv; rfl
  | wrap _ hv' _ _ ih => subst hv'; simpa only [Value.toBC] using ih
  | var hv hv' _ _ => subst hv hv'; simp only [Value.toBC]
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      simp only [Value.toBC, BC.Value.tuple.injEq]
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      simp only [List.getElem_map]
      exact ih i (by simpa using h2)
  | deadMutBorrow hv hv' _ => subst hv hv'; simp only [Value.toBC]
  | mutBorrow hv hv' _ ih => subst hv hv'; simp only [Value.toBC, ih]
  | cyclicMutBorrow hv hv' _ _ => subst hv hv'; simp only [Value.toBC]
  | virtualMutLoan hv hv' _ _ => subst hv hv'; simp only [Value.toBC]
  | fakeMutLoan hv hv' _ ih => subst hv hv'; simp only [Value.toBC, ih]
  | @shrLoan _ _ _ vis _ _ _ _ hv hv' _ ih =>
      subst hv hv'
      cases vis with
      | true => simp only [Value.toBC, ih]
      | false => simp only [Value.toBC, ih]
  | activatedResBorrow hv hv' _ _ => subst hv hv'; simp only [Value.toBC]
  | @resLoan _ _ _ res vis _ _ _ _ _ _ _ _ _ _ hv hv' _ ih =>
      subst hv hv'
      cases res with
      | true => simp only [Value.toBC, ih]
      | false =>
          cases vis with
          | true => simp only [Value.toBC]
          | false => simp only [Value.toBC]
  | activatedResLoan hv hv' _ _ _ => subst hv hv'; simp only [Value.toBC]
  | @cyclicResLoan _ _ _ vis _ _ _ _ _ _ _ _ hv hv' _ _ =>
      subst hv hv'
      cases vis with
      | true => simp only [Value.toBC]
      | false => simp only [Value.toBC]
  | box hv hv' _ ih => subst hv hv'; simp only [Value.toBC, ih]
  | @adt _ _ _ T n cons αs τs vs vs' ηs ηs' hv hv' hlen _ ih =>
      subst hv hv'
      cases cons with
      | true =>
          simp only [Value.toBC, BC.Value.cons.injEq, true_and]
          apply List.ext_getElem (by simp [hlen])
          intro i h1 h2
          simp only [List.getElem_map]
          exact ih i (by simpa using h2)
      | false =>
          cases αs with
          | some αs => simp only [Value.toBC]
          | none => simp only [Value.toBC]
  | botSome hv hv' _ _ => subst hv hv'; simp only [Value.toBC]
  | @ifThenElse _ _ _ _ b _ _ _ _ hv hv' _ ih =>
      subst hv hv'
      cases b with
      | true => simp only [Value.toBC, ih]
      | false => simp only [Value.toBC, ih]
  | ghost hv hv' _ _ ih => subst hv hv'; simpa only [Value.toBC] using ih

theorem Value.Rehide.compatType {D : BC.DeclCtx} {Y : Finset Lifetime} {typed : Bool}
    {v v' : Value} {τ : BC.Value} (h : Value.Rehide Y typed v v') (hc : CompatType D v τ) :
    CompatType D v' τ := by
  unfold CompatType
  rw [h.toBC_eq]
  exact hc

private theorem Values.WeakWellFormed.of_rehide {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), vs[i].WeakWellFormed D Δ →
      (vs'[i]'(hlen ▸ hi)).WeakWellFormed D Δ)
    (hvs : Values.WeakWellFormed D Δ vs) : Values.WeakWellFormed D Δ vs' := by
  apply Values.WeakWellFormed.of_mem
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hi' : i < vs.length := hlen ▸ hi
  exact h i hi' (hvs.get (List.getElem?_eq_getElem hi'))

/-- Replacing hidden lists keeps weak well-formedness. -/
theorem Value.Rehide.weakWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Y : Finset Lifetime} {typed : Bool} {v v' : Value}
    (h : Value.Rehide Y typed v v') : v.WeakWellFormed D Δ → v'.WeakWellFormed D Δ := by
  induction h with
  | refl hv => subst hv; exact id
  | wrap _ hv' _ _ ih =>
      subst hv'
      intro hw
      exact ih hw
  | var hv hv' hr ih =>
      subst hv hv'
      intro hw
      obtain ⟨τ, hl, ht, hc, hw⟩ := hw
      exact ⟨τ, hl, ht, hr.compatType hc, ih hw⟩
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro hw
      exact Values.WeakWellFormed.of_rehide hlen ih hw
  | deadMutBorrow hv hv' _ => subst hv hv'; exact id
  | mutBorrow hv hv' hr ih =>
      subst hv hv'
      intro hw
      obtain ⟨hc, hw, hrest⟩ := hw
      exact ⟨hr.compatType hc, ih hw, hrest⟩
  | cyclicMutBorrow hv hv' hr ih =>
      subst hv hv'
      intro hw
      obtain ⟨h₁, hc, hw, hrest⟩ := hw
      exact ⟨h₁, hr.compatType hc, ih hw, hrest⟩
  | virtualMutLoan hv hv' hr ih =>
      subst hv hv'
      intro hw
      obtain ⟨hw, hc, hrest⟩ := hw
      exact ⟨ih hw, hr.compatType hc, hrest⟩
  | fakeMutLoan hv hv' _ ih => subst hv hv'; exact ih
  | shrLoan hv hv' _ ih => subst hv hv'; exact ih
  | activatedResBorrow hv hv' hr ih =>
      subst hv hv'
      intro hw
      obtain ⟨h₁, hw, hc⟩ := hw
      exact ⟨h₁, ih hw, hr.compatType hc⟩
  | resLoan hv hv' hr ih =>
      subst hv hv'
      intro hw
      obtain ⟨hw, hc, hrest⟩ := hw
      exact ⟨ih hw, hr.compatType hc, hrest⟩
  | activatedResLoan hv hv' _ hr ih =>
      subst hv hv'
      intro hw
      obtain ⟨h₁, hw, hc⟩ := hw
      exact ⟨h₁, ih hw, hr.compatType hc⟩
  | cyclicResLoan hv hv' _ ih =>
      subst hv hv'
      intro hw
      obtain ⟨hw, hrest⟩ := hw
      exact ⟨ih hw, hrest⟩
  | box hv hv' _ ih => subst hv hv'; exact ih
  | @adt _ _ _ T n cons αs? τs vs vs' ηs ηs' hv hv' hlen hr ih =>
      subst hv hv'
      intro hw
      obtain ⟨⟨T_d, hd, hshape, hα, hτ, hn, hfields⟩, hvalues, hargs⟩ := hw
      refine ⟨⟨T_d, hd, hshape, hα, hτ, hn, ?_⟩, Values.WeakWellFormed.of_rehide hlen ih hvalues,
        hargs⟩
      intro _ τf' hτf'
      subst τf'
      obtain ⟨hflen, hcompat⟩ := hfields _ rfl
      have ha : ((αs?.getD (List.replicate T_d.lifetimes.length none)).map
          BC.LftVar.ofOpt).length = T_d.lifetimes.length := by
        simp only [List.length_map]
        cases αs? with
        | none => simp
        | some as => exact hα as rfl
      have hheader : (BC.Value.adt T ((αs?.getD (List.replicate T_d.lifetimes.length none)).map
          BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
        BC.Value.WellFormedL.adt_iff.mpr
          ⟨⟨T_d, hd, ha.symm, hτ.symm⟩, (fun _x _hx => (hargs _x _hx).toL)⟩
      have hcl : ∀ τ ∈ τs, τ.Closed := fun τ h => (hargs τ h).closed
      have hflen' : (T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length none)) τs
          (ηs'.map some)).length = (T_d.fieldTypes n (αs?.getD
            (List.replicate T_d.lifetimes.length none)) τs (ηs.map some)).length := by
        simp only [BC.TypeDecl.fieldTypes, List.length_map]
      refine ⟨hlen.symm.trans (hflen.trans hflen'.symm), ?_⟩
      intro k hk hk'
      have hkv : k < vs.length := hlen ▸ hk
      have hkf : k < (T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length none)) τs
          (ηs.map some)).length := hflen' ▸ hk'
      have hc := BC.TypeDecl.fieldTypes_compatRec (γs := ηs.map some)
        (γs' := ηs'.map some) hD hd hheader hheader rfl hcl hcl k hkf hk'
      exact (hr k hkv).compatType ((hcompat k hkv hkf).trans hc)
  | botSome hv hv' hr ih =>
      subst hv hv'
      intro hw
      obtain ⟨hc, hw, hrest⟩ := hw
      exact ⟨hr.compatType hc, ih hw, hrest⟩
  | ifThenElse hv hv' hr ih =>
      subst hv hv'
      intro hw
      obtain ⟨hw, h₁, hc, hrest⟩ := hw
      exact ⟨ih hw, h₁, hr.compatType hc, hrest⟩
  | ghost hv hv' _ _ ih => subst hv hv'; exact ih

/-- Replacing hidden lists keeps the LLBC conversion. -/
theorem Value.Rehide.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Y : Finset Lifetime}
    {typed : Bool} {v v' : Value} (h : Value.Rehide Y typed v v') :
    ∀ {w : LLBC.Value}, ToLLBC D Δ v w → ToLLBC D Δ v' w := by
  induction h with
  | refl hv => subst hv; exact id
  | wrap _ hv' _ _ ih =>
      subst hv'
      intro w hw
      exact .ghost rfl (ih hw)
  | var hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      exact ih hw
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      obtain ⟨ws, rfl, hws⟩ := hw
      refine ⟨ws, rfl, List.forall₂_of_length_eq_of_get (hlen.symm.trans hws.length_eq) ?_⟩
      intro i hi hj
      have hi' : i < _ := hlen ▸ hi
      exact ih i hi' (hws.get hi' (hws.length_eq ▸ hi'))
  | deadMutBorrow hv hv' _ =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      exact hw
  | mutBorrow hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      obtain ⟨w_c, rfl, hc⟩ := hw
      exact ⟨w_c, rfl, ih hc⟩
  | cyclicMutBorrow hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      obtain ⟨τ, w_c, rfl, hτ, hc⟩ := hw
      exact ⟨τ, w_c, rfl, hτ, ih hc⟩
  | virtualMutLoan hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      exact ih hw
  | fakeMutLoan hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      exact ih hw
  | shrLoan hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      obtain ⟨w₀, rfl, hc⟩ := hw
      exact ⟨w₀, rfl, ih hc⟩
  | activatedResBorrow hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      exact ih hw
  | resLoan hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      obtain ⟨τ, w_c, rfl, hc, hτ⟩ := hw
      exact ⟨τ, w_c, rfl, ih hc, hτ⟩
  | activatedResLoan hv hv' _ _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      exact ih hw
  | cyclicResLoan hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      obtain ⟨τ, w_c, rfl, hc, hτ⟩ := hw
      exact ⟨τ, w_c, rfl, ih hc, hτ⟩
  | box hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      obtain ⟨id_box, w₀, rfl, hc⟩ := hw
      exact ⟨id_box, w₀, rfl, ih hc⟩
  | adt hv hv' hlen _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      obtain ⟨τs', ws, rfl, hτs, hws⟩ := hw
      refine ⟨τs', ws, rfl, hτs,
        List.forall₂_of_length_eq_of_get (hlen.symm.trans hws.length_eq) ?_⟩
      intro i hi hj
      have hi' : i < _ := hlen ▸ hi
      exact ih i hi' (hws.get hi' (hws.length_eq ▸ hi'))
  | botSome hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      exact ih hw
  | ifThenElse hv hv' _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      exact ih hw
  | ghost hv hv' _ _ ih =>
      subst hv hv'
      intro w hw
      rw [ToLLBC.cases_iff] at hw ⊢
      exact ih hw

/-- Every binding of the rehidden environment rehides a binding of the original one. -/
theorem Env.Rehide.mem_bindings {Y : Finset Lifetime} {Ω Ω' : Env} (h : Env.Rehide Y Ω Ω')
    {p : Binder × Value} (hp : p ∈ Ω'.bindings) :
    ∃ q ∈ Ω.bindings, Value.Rehide Y false q.2 p.2 := by
  obtain ⟨elems⟩ := Ω
  obtain ⟨elems'⟩ := Ω'
  unfold Env.Rehide at h
  simp only at h
  induction h with
  | nil => simp [Env.bindings] at hp
  | @cons e e' es es' he _ ih =>
      rcases he with ⟨rfl, rfl⟩ | ⟨b, v, v', rfl, rfl, hv⟩
      · simp only [Env.bindings, List.filterMap_cons] at hp
        obtain ⟨q, hq, hr⟩ := ih (by simpa only [Env.bindings] using hp)
        exact ⟨q, by simpa only [Env.bindings, List.filterMap_cons] using hq, hr⟩
      · simp only [Env.bindings, List.filterMap_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨(b, v), by simp [Env.bindings], hv⟩
        · obtain ⟨q, hq, hr⟩ := ih (by simpa only [Env.bindings] using hp)
          refine ⟨q, ?_, hr⟩
          simp only [Env.bindings, List.filterMap_cons, List.mem_cons]
          exact .inr (by simpa only [Env.bindings] using hq)

theorem Env.Rehide.weak_bindings {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Y : Finset Lifetime} {Ω Ω' : Env} (h : Env.Rehide Y Ω Ω')
    (hb : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) :
    ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ := by
  intro p hp
  obtain ⟨q, hq, hr⟩ := h.mem_bindings hp
  exact hr.weakWellFormed hD (hb q hq)

theorem Env.Rehide.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Y : Finset Lifetime}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} (h : Env.Rehide Y Ω Ω') (hl : EnvToLLBC D Δ Ω Ω_l) :
    EnvToLLBC D Δ Ω' Ω_l := by
  induction hl generalizing Ω' with
  | empty hΩ hΩl =>
      subst hΩ
      unfold Env.Rehide at h
      obtain ⟨elems'⟩ := Ω'
      simp only at h
      cases h
      exact .empty rfl hΩl
  | frame hΩ hΩl _ ih =>
      rename_i Ω₀ _ _ _
      subst hΩ
      unfold Env.Rehide at h
      obtain ⟨elems'⟩ := Ω'
      simp only [Env.pushFrame] at h
      cases h with
      | cons he hrest =>
          rename_i e' es'
          rcases he with ⟨_, rfl⟩ | ⟨b, v, v', hfalse, _, _⟩
          · exact .frame (Ω'_r := ⟨es'⟩) rfl hΩl (ih hrest)
          · cases hfalse
  | binding hΩ hΩl hv _ ih =>
      subst hΩ
      unfold Env.Rehide at h
      obtain ⟨elems'⟩ := Ω'
      simp only at h
      cases h with
      | cons he hrest =>
          rename_i e' es'
          rcases he with ⟨hfalse, _⟩ | ⟨b, v, v', hb, rfl, hr⟩
          · cases hfalse
          · cases hb
            exact .binding (Ω'_r := ⟨es'⟩) rfl hΩl (hr.toLLBC hv) (ih hrest)

/-- The reads of a rehidden environment have the memory facts of weakly well-formed values. -/
theorem Env.Rehide.reorgMemory {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Y : Finset Lifetime} {Ω Ω' : Env} (h : Env.Rehide Y Ω Ω')
    (hweak : Ω.WeakWellFormed D Δ Γ) : ReorgMemory D Δ Ω' := by
  refine ⟨hweak.declsWf, ?_⟩
  intro π u hr
  cases hr with
  | base hl hp =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      have hv := h.weak_bindings hweak.declsWf hweak.bindingsWf _ hb
      exact MemoryFacts.of_weak hweak.declsWf hweak.tyVarsWf (hv.read hp)

/-! ### Paths through a rehiding

A wrap `GH(w, η⃗)` inserts a `loan` step above the wrapped value; every other step of
`Value.Rehide` keeps the paths. The path map is determined by the two values: `v'` wraps
(a rehiding of) `v` exactly when it has one more ghost holder at its root. -/

/-- The number of ghost holders at the root of a value. -/
def Value.ghostDepth : Value → Nat
  | .ghost v _ => v.ghostDepth + 1
  | _ => 0

/-- The content of `v'` when `v'` is a wrap of a rehiding of `v`. -/
def Value.rehideUnwrap (v v' : Value) : Option Value :=
  match v' with
  | .ghost w _ => if w.ghostDepth = v.ghostDepth then some w else none
  | _ => none

theorem Value.sizeOf_rehideUnwrap {v v' w : Value} (h : Value.rehideUnwrap v v' = some w) :
    sizeOf w < sizeOf v' := by
  unfold Value.rehideUnwrap at h
  split at h
  · rename_i u ηs
    split at h
    · cases h
      simp only [Value.ghost.sizeOf_spec]
      omega
    · cases h
  · cases h

/-- The image in `v'` of a path of `v`, for `v ≈_hidden v'`: it points to the rehiding of the
    value at the path (below the ghost holder when that value is wrapped). -/
def Value.rehideMap (v v' : Value) (P : PathElems) : PathElems :=
  match hu : Value.rehideUnwrap v v' with
  | some w =>
      have := Value.sizeOf_rehideUnwrap hu
      .loan :: Value.rehideMap v w P
  | none =>
      match P with
      | [] => []
      | e :: P =>
          match v.childAt e, hc' : v'.childAt e with
          | some c, some c' =>
              have := Value.sizeOf_childAt hc'
              e :: Value.rehideMap c c' P
          | _, _ => e :: P
termination_by sizeOf v'

theorem Value.rehideMap_of_unwrap {v v' w : Value} {P : PathElems}
    (h : Value.rehideUnwrap v v' = some w) :
    Value.rehideMap v v' P = .loan :: Value.rehideMap v w P := by
  rw [Value.rehideMap.eq_def]
  split
  · rename_i w' hw'
    rw [h] at hw'
    cases hw'
    rfl
  · rename_i hw'
    rw [h] at hw'
    cases hw'

theorem Value.rehideMap_nil {v v' : Value} (h : Value.rehideUnwrap v v' = none) :
    Value.rehideMap v v' [] = [] := by
  rw [Value.rehideMap.eq_def]
  split
  · rename_i w' hw'
    rw [h] at hw'
    cases hw'
  · rfl

theorem Value.rehideMap_cons {v v' c c' : Value} {e : PathElem} {P : PathElems}
    (h : Value.rehideUnwrap v v' = none) (hc : v.childAt e = some c)
    (hc' : v'.childAt e = some c') :
    Value.rehideMap v v' (e :: P) = e :: Value.rehideMap c c' P := by
  rw [Value.rehideMap.eq_def]
  split
  · rename_i w' hw'
    rw [h] at hw'
    cases hw'
  · dsimp only
    split
    · rename_i d d' hd hd'
      rw [hc] at hd
      rw [hc'] at hd'
      cases hd
      cases hd'
      rfl
    · rename_i hne
      exact (hne c c' hc hc').elim

theorem Value.rehideUnwrap_self (v : Value) : Value.rehideUnwrap v v = none := by
  unfold Value.rehideUnwrap
  split
  · simp [Value.ghostDepth]
  · rfl

theorem Value.rehideMap_cons_of_none {v v' : Value} {e : PathElem} {P : PathElems}
    (h : Value.rehideUnwrap v v' = none) (hc : v.childAt e = none) :
    Value.rehideMap v v' (e :: P) = e :: P := by
  rw [Value.rehideMap.eq_def]
  split
  · rename_i w' hw'
    rw [h] at hw'
    cases hw'
  · dsimp only
    split
    · rename_i d d' hd hd'
      rw [hc] at hd
      cases hd
    · rfl

theorem Value.rehideMap_self (v : Value) (P : PathElems) : Value.rehideMap v v P = P := by
  induction P generalizing v with
  | nil => exact Value.rehideMap_nil (Value.rehideUnwrap_self v)
  | cons e P ih =>
      cases hc : v.childAt e with
      | none => exact Value.rehideMap_cons_of_none (Value.rehideUnwrap_self v) hc
      | some c => rw [Value.rehideMap_cons (Value.rehideUnwrap_self v) hc hc, ih]

/-- At an untyped position the ghost holders at the root are kept. -/
theorem Value.Rehide.ghostDepth_eq {Y : Finset Lifetime} {typed : Bool} {v v' : Value}
    (h : Value.Rehide Y typed v v') : typed = false → v'.ghostDepth = v.ghostDepth := by
  induction h with
  | refl hv => intro _; subst hv; rfl
  | wrap ht _ _ _ _ => intro hf; rw [ht] at hf; cases hf
  | var hv hv' _ _ => intro _; subst hv hv'; rfl
  | tuple hv hv' _ _ _ => intro _; subst hv hv'; rfl
  | deadMutBorrow hv hv' _ => intro _; subst hv hv'; rfl
  | mutBorrow hv hv' _ _ => intro _; subst hv hv'; rfl
  | cyclicMutBorrow hv hv' _ _ => intro _; subst hv hv'; rfl
  | virtualMutLoan hv hv' _ _ => intro _; subst hv hv'; rfl
  | fakeMutLoan hv hv' _ _ => intro _; subst hv hv'; rfl
  | shrLoan hv hv' _ _ => intro _; subst hv hv'; rfl
  | activatedResBorrow hv hv' _ _ => intro _; subst hv hv'; rfl
  | resLoan hv hv' _ _ => intro _; subst hv hv'; rfl
  | activatedResLoan hv hv' _ _ _ => intro _; subst hv hv'; rfl
  | cyclicResLoan hv hv' _ _ => intro _; subst hv hv'; rfl
  | box hv hv' _ _ => intro _; subst hv hv'; rfl
  | adt hv hv' _ _ _ => intro _; subst hv hv'; rfl
  | botSome hv hv' _ _ => intro _; subst hv hv'; rfl
  | ifThenElse hv hv' _ _ => intro _; subst hv hv'; rfl
  | ghost hv hv' _ _ ih =>
      intro _
      subst hv hv'
      simp only [Value.ghostDepth, ih rfl]

/-- At an untyped position the root of a rehiding is not a wrap. -/
theorem Value.Rehide.unwrap_none {Y : Finset Lifetime} {v v' : Value}
    (h : Value.Rehide Y false v v') : Value.rehideUnwrap v v' = none := by
  unfold Value.rehideUnwrap
  split
  · rename_i u ηs
    split
    · rename_i he
      cases h with
      | refl hv => cases hv; simp only [Value.ghostDepth] at he; omega
      | wrap ht _ _ _ => cases ht
      | ghost hv hv' _ hin =>
          cases hv
          cases hv'
          have := hin.ghostDepth_eq rfl
          simp only [Value.ghostDepth] at he
          omega
      | var _ hv' _ | tuple _ hv' _ _ | deadMutBorrow _ hv' _ | mutBorrow _ hv' _
      | cyclicMutBorrow _ hv' _ | virtualMutLoan _ hv' _ | fakeMutLoan _ hv' _
      | shrLoan _ hv' _ | activatedResBorrow _ hv' _ | resLoan _ hv' _
      | activatedResLoan _ hv' _ _ | cyclicResLoan _ hv' _ | box _ hv' _ | adt _ hv' _ _
      | botSome _ hv' _ | ifThenElse _ hv' _ => cases hv'
    · rfl
  · rfl

/-- The paths of `v` and of a rehiding `v'` correspond through `Value.rehideMap`; the
    backward direction is restricted to non-ghost values (a wrap's holder has no preimage). -/
def Value.RehidePaths (Y : Finset Lifetime) (v v' : Value) : Prop :=
  (∀ {P : PathElems} {u : Value}, Read v P u →
    ∃ u', Read v' (Value.rehideMap v v' P) u' ∧ Value.Rehide Y false u u') ∧
  (∀ {Q : PathElems} {u' : Value}, Read v' Q u' → (∀ w ηs, u' ≠ .ghost w ηs) →
    ∃ P u, Read v P u ∧ Value.rehideMap v v' P = Q ∧ Value.Rehide Y false u u')

theorem Value.RehidePaths.refl {Y : Finset Lifetime} (v : Value) : Value.RehidePaths Y v v := by
  constructor
  · intro P u hr
    exact ⟨u, by rw [Value.rehideMap_self]; exact hr, .refl rfl⟩
  · intro Q u' hr _
    exact ⟨Q, u', hr, Value.rehideMap_self v Q, .refl rfl⟩

theorem Value.RehidePaths.of_children {Y : Finset Lifetime} {v v' : Value}
    (hself : Value.Rehide Y false v v')
    (hf : ∀ e c, v.childAt e = some c → ∃ c', v'.childAt e = some c' ∧ Value.RehidePaths Y c c')
    (hb : ∀ e c', v'.childAt e = some c' → ∃ c, v.childAt e = some c ∧ Value.RehidePaths Y c c') :
    Value.RehidePaths Y v v' := by
  have hu := hself.unwrap_none
  constructor
  · intro P u hr
    cases P with
    | nil =>
        have he := hr.det (.base rfl rfl)
        subst he
        exact ⟨v', by rw [Value.rehideMap_nil hu]; exact .base rfl rfl, hself⟩
    | cons e P =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        obtain ⟨c', hc', hp⟩ := hf e c hc
        obtain ⟨u', hr', hu'⟩ := hp.1 hr
        exact ⟨u', by rw [Value.rehideMap_cons hu hc hc']; exact Read.cons_iff.mpr ⟨c', hc', hr'⟩,
          hu'⟩
  · intro Q u' hr hng
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        subst he
        exact ⟨[], v, .base rfl rfl, Value.rehideMap_nil hu, hself⟩
    | cons e Q =>
        obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp hr
        obtain ⟨c, hc, hp⟩ := hb e c' hc'
        obtain ⟨P, u, hr₀, hmap, hu'⟩ := hp.2 hr hng
        exact ⟨e :: P, u, Read.cons_iff.mpr ⟨c, hc, hr₀⟩,
          by rw [Value.rehideMap_cons hu hc hc', hmap], hu'⟩

theorem Value.RehidePaths.wrap {Y : Finset Lifetime} {v w : Value} {ηs : List Lifetime}
    (hd : w.ghostDepth = v.ghostDepth) (h : Value.RehidePaths Y v w) :
    Value.RehidePaths Y v (.ghost w ηs) := by
  have hu : Value.rehideUnwrap v (.ghost w ηs) = some w := by
    simp [Value.rehideUnwrap, hd]
  constructor
  · intro P u hr
    obtain ⟨u', hr', hu'⟩ := h.1 hr
    exact ⟨u', by rw [Value.rehideMap_of_unwrap hu]; exact Read.ghost rfl rfl hr', hu'⟩
  · intro Q u' hr hng
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        exact (hng w ηs he).elim
    | cons e Q =>
        obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp hr
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc'
            subst hc'
            obtain ⟨P, u, hr₀, hmap, hu'⟩ := h.2 hr hng
            exact ⟨P, u, hr₀, by rw [Value.rehideMap_of_unwrap hu, hmap], hu'⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc'

/-- The paths of a value and of its rehiding correspond. -/
theorem Value.Rehide.paths {Y : Finset Lifetime} {typed : Bool} {v v' : Value}
    (h : Value.Rehide Y typed v v') : Value.RehidePaths Y v v' := by
  induction h with
  | refl hv => subst hv; exact .refl _
  | wrap _ hv' _ hin ih => subst hv'; exact .wrap (hin.ghostDepth_eq rfl) ih
  | deadMutBorrow hv hv' hsub =>
      subst hv hv'
      refine .of_children (.deadMutBorrow rfl rfl hsub) ?_ ?_
      · intro e c hc
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | var hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.var rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | var =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | var =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.mutBorrow rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.cyclicMutBorrow rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | loan | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | loan | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.virtualMutLoan rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.fakeMutLoan rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | shrLoan hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.shrLoan rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrow hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.activatedResBorrow rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | resLoan hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.resLoan rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoan hv hv' hsub hin ih =>
      subst hv hv'
      refine .of_children (.activatedResLoan rfl rfl hsub hin) ?_ ?_
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.cyclicResLoan rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | box hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.box rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | botSome hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.botSome rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | loan | cycle | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | loan | cycle | field i | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse hv hv' hin ih =>
      subst hv hv'
      refine .of_children (.ifThenElse rfl rfl hin) ?_ ?_
      · intro e c hc
        cases e with
        | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | loan | cycle | bot | field i => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | loan | cycle | bot | field i => simp [Value.childAt] at hc
  | ghost hv hv' hsub hin ih =>
      subst hv hv'
      refine .of_children (.ghost rfl rfl hsub hin) ?_ ?_
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨_, rfl, ih⟩
        | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | tuple hv hv' hlen hs ih =>
      subst hv hv'
      refine .of_children (.tuple rfl rfl hlen hs) ?_ ?_
      · intro e c hc
        cases e with
        | field i =>
            obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hc
            subst he
            exact ⟨_, List.getElem?_eq_getElem (by omega), ih i hi⟩
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | field i =>
            obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hc
            subst he
            exact ⟨_, List.getElem?_eq_getElem (by omega), ih i (by omega)⟩
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt hv hv' hlen hs ih =>
      subst hv hv'
      refine .of_children (.adt rfl rfl hlen hs) ?_ ?_
      · intro e c hc
        cases e with
        | field i =>
            obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hc
            subst he
            exact ⟨_, List.getElem?_eq_getElem (by omega), ih i hi⟩
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
      · intro e c hc
        cases e with
        | field i =>
            obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hc
            subst he
            exact ⟨_, List.getElem?_eq_getElem (by omega), ih i (by omega)⟩
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- At an untyped position a rehiding keeps the loan, borrow and cycle heads. -/
theorem Value.Rehide.heads {Y : Finset Lifetime} {u u' : Value}
    (h : Value.Rehide Y false u u') :
    WeakHeads.loan u = WeakHeads.loan u' ∧ WeakHeads.borrow u = WeakHeads.borrow u' ∧
      u.cycleHead = u'.cycleHead := by
  cases h with
  | refl hv => subst hv; exact ⟨rfl, rfl, rfl⟩
  | wrap ht _ _ _ => cases ht
  | cyclicMutBorrow hv hv' hin =>
      subst hv hv'
      refine ⟨rfl, ?_, rfl⟩
      simp only [WeakHeads.borrow, hin.toBC_eq]
  | var hv hv' _ | tuple hv hv' _ _ | deadMutBorrow hv hv' _ | mutBorrow hv hv' _
  | virtualMutLoan hv hv' _ | fakeMutLoan hv hv' _ | shrLoan hv hv' _
  | activatedResBorrow hv hv' _ | resLoan hv hv' _ | activatedResLoan hv hv' _ _
  | cyclicResLoan hv hv' _ | box hv hv' _ | adt hv hv' _ _ | botSome hv hv' _
  | ifThenElse hv hv' _ | ghost hv hv' _ _ =>
      subst hv hv'
      exact ⟨rfl, rfl, rfl⟩

private theorem Env.Rehide.bindings_forall₂ {Y : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.Rehide Y Ω Ω') :
    List.Forall₂ (fun p q : Binder × Value => Value.Rehide Y false p.2 q.2)
      Ω.bindings Ω'.bindings := by
  obtain ⟨elems⟩ := Ω
  obtain ⟨elems'⟩ := Ω'
  unfold Env.Rehide at h
  simp only at h
  induction h with
  | nil => exact .nil
  | @cons e e' es es' he _ ih =>
      rcases he with ⟨rfl, rfl⟩ | ⟨b, v, v', rfl, rfl, hv⟩
      · simpa only [Env.bindings, List.filterMap_cons] using ih
      · simp only [Env.bindings, List.filterMap_cons]
        exact .cons hv (by simpa only [Env.bindings] using ih)

private theorem forall₂_getElem?_fwd {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {i : Nat} {a : α} (ha : l[i]? = some a) :
    ∃ b, l'[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | @cons x y xs ys hxy _ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          exact ⟨y, rfl, hxy⟩
      | succ i => exact ih (by simpa using ha)

private theorem forall₂_getElem?_back {α β : Type} {R : α → β → Prop} {l : List α}
    {l' : List β} (h : List.Forall₂ R l l') {i : Nat} {b : β} (hb : l'[i]? = some b) :
    ∃ a, l[i]? = some a ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hb
  | @cons x y xs ys hxy _ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb
          exact ⟨x, rfl, hxy⟩
      | succ i => exact ih (by simpa using hb)

theorem Env.Rehide.lookup {Y : Finset Lifetime} {Ω Ω' : Env} (h : Env.Rehide Y Ω Ω')
    {i : Nat} {v : Value} (hl : Ω.lookup i = some v) :
    ∃ v', Ω'.lookup i = some v' ∧ Value.Rehide Y false v v' := by
  unfold Env.lookup at hl ⊢
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨q, hq, hr⟩ := forall₂_getElem?_fwd h.bindings_forall₂ hp
  exact ⟨q.2, by rw [hq]; rfl, hr⟩

theorem Env.Rehide.lookup_back {Y : Finset Lifetime} {Ω Ω' : Env} (h : Env.Rehide Y Ω Ω')
    {i : Nat} {v' : Value} (hl : Ω'.lookup i = some v') :
    ∃ v, Ω.lookup i = some v ∧ Value.Rehide Y false v v' := by
  unfold Env.lookup at hl ⊢
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨p, hp, hr⟩ := forall₂_getElem?_back h.bindings_forall₂ hq
  exact ⟨p.2, by rw [hp]; rfl, hr⟩

/-- The image of a path through `Ω ≈_hidden Ω'`. -/
def Env.rehidePath (Ω Ω' : Env) (π : Path) : Path :=
  ⟨π.pos, match Ω.lookup π.pos, Ω'.lookup π.pos with
    | some v, some v' => Value.rehideMap v v' π.projs
    | _, _ => π.projs⟩

theorem Env.rehidePath_of_lookup {Ω Ω' : Env} {π : Path} {v v' : Value}
    (hl : Ω.lookup π.pos = some v) (hl' : Ω'.lookup π.pos = some v') :
    Env.rehidePath Ω Ω' π = ⟨π.pos, Value.rehideMap v v' π.projs⟩ := by
  simp only [Env.rehidePath, hl, hl']

theorem Env.Rehide.read_forward {Y : Finset Lifetime} {Ω Ω' : Env} (h : Env.Rehide Y Ω Ω')
    {π : Path} {u : Value} (hr : EnvRead Ω π u) :
    ∃ u', EnvRead Ω' (Env.rehidePath Ω Ω' π) u' ∧ Value.Rehide Y false u u' := by
  cases hr with
  | base hl hp =>
      obtain ⟨v', hl', hv⟩ := h.lookup hl
      obtain ⟨u', hr', hu'⟩ := hv.paths.1 hp
      exact ⟨u', by rw [Env.rehidePath_of_lookup hl hl']; exact .base hl' hr', hu'⟩

theorem Env.Rehide.read_back {Y : Finset Lifetime} {Ω Ω' : Env} (h : Env.Rehide Y Ω Ω')
    {ρ : Path} {u' : Value} (hr : EnvRead Ω' ρ u') (hng : ∀ w ηs, u' ≠ .ghost w ηs) :
    ∃ π u, EnvRead Ω π u ∧ Env.rehidePath Ω Ω' π = ρ ∧ Value.Rehide Y false u u' := by
  cases hr with
  | base hl' hp =>
      obtain ⟨v, hl, hv⟩ := h.lookup_back hl'
      obtain ⟨P, u, hr₀, hmap, hu⟩ := hv.paths.2 hp hng
      refine ⟨⟨ρ.pos, P⟩, u, .base hl hr₀, ?_, hu⟩
      rw [Env.rehidePath_of_lookup (π := ⟨ρ.pos, P⟩) hl hl']
      simp only [hmap]

/-- Replacing hidden lists keeps weak well-formedness of the environment. -/
theorem Env.Rehide.weakWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Y : Finset Lifetime} {Ω Ω' : Env} (h : Env.Rehide Y Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ) : Ω'.WeakWellFormed D Δ Γ := by
  apply hs.relocate_heads (h.weak_bindings hs.declsWf hs.bindingsWf)
    (fun π ρ => Env.rehidePath Ω Ω' π = ρ)
  · intro π v hr _
    obtain ⟨u', hr', hu⟩ := h.read_forward hr
    obtain ⟨hl, hb, _⟩ := hu.heads
    exact ⟨_, u', hr', rfl, hl, hb⟩
  · intro ρ w hr hid
    have hng : ∀ w' ηs, w ≠ .ghost w' ηs := by
      intro w' ηs he
      subst he
      rcases hid with hid | hid
      · exact hid rfl
      · exact hid rfl
    obtain ⟨π, u, hr₀, hmap, hu⟩ := h.read_back hr hng
    obtain ⟨hl, hb, _⟩ := hu.heads
    exact ⟨π, u, hr₀, hmap, hl, hb⟩
  · intro π ρ ρ' v v' hR hR' _ _ _ _
    exact hR'.symm.trans hR

/-- Replacing hidden lists keeps the cyclic pairs closed. -/
theorem Env.Rehide.closedCycles {Y : Finset Lifetime} {Ω Ω' : Env} (h : Env.Rehide Y Ω Ω')
    (hc : Ω.ClosedCycles) : Ω'.ClosedCycles := by
  apply Env.ClosedCycles.of_roots
  intro i v' hl'
  obtain ⟨v, hl, hv⟩ := h.lookup_back hl'
  exact hv.closedCycles (hc.root hl)

end BorrowCheck.LLBCA

end
