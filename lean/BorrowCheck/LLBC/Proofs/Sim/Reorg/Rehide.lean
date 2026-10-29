module

public import BorrowCheck.LLBCA.Hidden
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBC.Proofs.Sim.Translation.Erasure
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Preservation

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

end BorrowCheck.LLBCA

end
