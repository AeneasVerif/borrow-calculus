module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutMapExt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBC.Proofs.Sim.Invariant
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.EndLifetimes

@[expose] public section

/-! # Reorg-RenameHidden on the weak invariant

`σ_nl(Ω) = L_σ(σ(Ω))` for the swap `σ` (`Env.substLifetimesNL_eq_layoutMap`). Renaming keeps
weak well-formedness (`Env.WeakWellFormed.renameLifetimes`); this file shows that the layout
map `L_φ`, which renames the lifetimes of the layout annotations only, keeps it too, in a fixed
lifetime context: every compatibility it observes relates types with their layout images,
which have the same shape. -/

namespace BorrowCheck.LLBCA

local notation "BCL" => BCValue.layoutMap

variable {D : BC.DeclCtx}

private theorem wfL {δ : BC.TyVarCtx} (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {τ : BC.Value} (h : τ.WellFormed D δ) : (BCL φ τ).WellFormed D δ :=
  BCValue.wellFormed_layoutMap hD φ h

private theorem cself {δ : BC.TyVarCtx} (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {τ : BC.Value} (h : τ.WellFormed D δ) : BC.Compat D τ (BCL φ τ) :=
  BC.Compat.self_layoutMap φ hD h.toL (BC.Value.WellFormed.closed _ h)

private theorem cpL {δ : BC.TyVarCtx} (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {τ τ' : BC.Value} (hτ : τ.WellFormed D δ) (hτ' : τ'.WellFormed D δ)
    (h : BC.Compat D τ τ') : BC.Compat D (BCL φ τ) (BCL φ τ') :=
  (cself hD φ hτ).symm.trans (h.trans (cself hD φ hτ'))

private theorem ctL {Δ : TyVarCtx} (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {v : Value} {τ : BC.Value} (hv : v.WeakWellFormed D Δ) (hτ : τ.WellFormed D Δ.toBC)
    (h : CompatType D v τ) : CompatType D (v.layoutMap φ) (BCL φ τ) := by
  unfold CompatType at h ⊢
  rw [Value.toBC_layoutMap]
  exact cpL hD φ (hv.toBCWF hD) hτ h

private theorem listL {δ : BC.TyVarCtx} (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {τ_f : BC.Value} {τs : List BC.Value} (hf : τ_f.WellFormed D δ)
    (h : ∀ τ ∈ τs, τ.WellFormed D δ ∧ BC.Compat D τ_f τ) :
    ∀ τ ∈ τs.map (BCL φ), τ.WellFormed D δ ∧ BC.Compat D (BCL φ τ_f) τ := by
  intro τ hτ
  obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
  exact ⟨wfL hD φ (h τ₀ hτ₀).1, cpL hD φ hf (h τ₀ hτ₀).1 (h τ₀ hτ₀).2⟩

mutual

/-- The layout map keeps weak well-formedness. -/
theorem Value.WeakWellFormed.layoutMap {Δ : TyVarCtx} (hD : D.WellFormed)
    (φ : Lifetime → Lifetime) {v : Value}
    (hw : v.WeakWellFormed D Δ) : (v.layoutMap φ).WeakWellFormed D Δ := by
  cases v with
  | lit q l => simp [Value.layoutMap, Value.WeakWellFormed]
  | var a v =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      exact ⟨τ, hl, ht, (ctL hD φ hv ht hc).trans (cself hD φ ht).symm,
        Value.WeakWellFormed.layoutMap hD φ hv⟩
  | tuple vs =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      exact Values.WeakWellFormed.layoutMap hD φ hw
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      exact ⟨wfL hD φ hw.1, listL hD φ hw.1 hw.2⟩
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hc, hv, ht, hc₀, ht₀⟩ := hw
      exact ⟨ctL hD φ hv ht hc, Value.WeakWellFormed.layoutMap hD φ hv, wfL hD φ ht,
        cpL hD φ ht ht₀ hc₀, wfL hD φ ht₀⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc ηs =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hc, hp, htc, hc₀, hp₀, hcc₀, htc₀⟩ := hw
      exact ⟨cpL hD φ hp htc hc, wfL hD φ hp, wfL hD φ htc, cpL hD φ hp hp₀ hc₀,
        wfL hD φ hp₀, cpL hD φ htc₀ htc hcc₀, wfL hD φ htc₀⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hc, hct, hv, hp, htc, hc₀, hp₀, hcc₀, htc₀⟩ := hw
      exact ⟨cpL hD φ hp htc hc, ctL hD φ hv htc hct, Value.WeakWellFormed.layoutMap hD φ hv,
        wfL hD φ hp, wfL hD φ htc, cpL hD φ hp hp₀ hc₀, wfL hD φ hp₀,
        cpL hD φ htc₀ htc hcc₀, wfL hD φ htc₀⟩
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hv, hct, ht, hts⟩ := hw
      exact ⟨Value.WeakWellFormed.layoutMap hD φ hv, ctL hD φ hv ht hct, wfL hD φ ht,
        listL hD φ ht hts⟩
  | fakeMutLoan α v | shrLoan vis ℓ α v | box v | ghost v _ =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      exact Value.WeakWellFormed.layoutMap hD φ (v := v) hw
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hc, h₀, ht⟩ := hw
      exact ⟨cpL hD φ h₀ ht hc, wfL hD φ h₀, wfL hD φ ht⟩
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨ht, hc, h₀⟩ := hw
      exact ⟨wfL hD φ ht, cpL hD φ h₀ ht hc, wfL hD φ h₀⟩
  | resBorrow res ℓ α₀ α p ts β₀ β f₀ f =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hc, hp, hf, hc₀, hf₀, hts⟩ := hw
      exact ⟨cpL hD φ hp hf hc, wfL hD φ hp, wfL hD φ hf, cpL hD φ hf hf₀ hc₀,
        wfL hD φ hf₀, listL hD φ hp hts⟩
  | activatedResBorrow α p β f v =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hrb, hv, hct⟩ := hw
      have hmb : (BC.Value.mutBorrow (do let a ← β; pure (BC.LftVar.free a)) f p).WellFormed
          D Δ.toBC := by
        obtain ⟨hc, hp, hf⟩ := BC.Value.WellFormedL.resBorrow_iff.mp hrb.toL
        obtain ⟨-, hcp, hcβ, hcf⟩ := BC.Value.WellFormed.closed _ hrb
        exact BC.Value.WellFormed.iff_closed_L.mpr
          ⟨⟨hcβ, hcf, hcp⟩, BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hc.symm, hf, hp⟩⟩
      exact ⟨by simpa only [BCValue.layoutMap] using wfL hD φ hrb,
        Value.WeakWellFormed.layoutMap hD φ hv,
        by simpa only [BCValue.layoutMap] using ctL hD φ hv hmb hct⟩
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hc, hf, hc₀, hf₀, hp, hts⟩ := hw
      exact ⟨cpL hD φ hf hp hc, wfL hD φ hf, cpL hD φ hf hf₀ hc₀, wfL hD φ hf₀, wfL hD φ hp,
        listL hD φ hp hts⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hv, hct, hc, hp, hf, hts⟩ := hw
      exact ⟨Value.WeakWellFormed.layoutMap hD φ hv, ctL hD φ hv hp hct, cpL hD φ hp hf hc,
        wfL hD φ hp, wfL hD φ hf, listL hD φ hf hts⟩
  | activatedResLoan α p c β f v ηs =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hrl, hv, hct⟩ := hw
      have hml : (BC.Value.mutLoan (do let a ← β; pure (BC.LftVar.free a)) f).WellFormed
          D Δ.toBC := by
        obtain ⟨-, -, -, -, hf⟩ := BC.Value.WellFormedL.resLoan_iff.mp hrl.toL
        obtain ⟨-, -, -, hcβ, hcf⟩ := BC.Value.WellFormed.closed _ hrl
        exact BC.Value.WellFormed.iff_closed_L.mpr
          ⟨⟨hcβ, hcf⟩, BC.Value.WellFormedL.mutLoan_iff.mpr hf⟩
      exact ⟨by simpa only [BCValue.layoutMap] using wfL hD φ hrl,
        Value.WeakWellFormed.layoutMap hD φ hv,
        by simpa only [BCValue.layoutMap] using ctL hD φ hv hml hct⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hv, hf, hts⟩ := hw
      exact ⟨Value.WeakWellFormed.layoutMap hD φ hv, wfL hD φ hf, listL hD φ hf hts⟩
  | adt T n cons αs? τs vs ηs =>
      obtain ⟨⟨T_d, hd, hcons, hαlen, hlenτ, hn, hfields⟩, hvs, hτs⟩ := hw
      have hvs' := Values.WeakWellFormed.layoutMap hD φ hvs
      obtain ⟨hlenvs, hct⟩ := hfields _ rfl
      have hfc : ∀ g : BC.Value → BC.Value,
          (∀ τ, τ.WellFormed D Δ.toBC → BC.Compat D τ (g τ)) →
          (∀ τ, τ.WellFormed D Δ.toBC → (g τ).WellFormed D Δ.toBC) →
          ∀ k (hk : k < (vs.map (Value.layoutMap φ)).length)
            (hk' : k < (T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length
              none)) (τs.map g) (ηs.map some)).length),
            CompatType D (vs.map (Value.layoutMap φ))[k]
              (T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length none))
                (τs.map g) (ηs.map some))[k] := by
        intro g hg hgw k hk hk'
        have hk₀ : k < vs.length := by simpa using hk
        have hkf : k < (T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length
            none)) τs (ηs.map some)).length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk'
        have hwk := (hvs.get (List.getElem?_eq_getElem hk₀)).toBCWF hD
        unfold CompatType
        simp only [List.getElem_map]
        rw [Value.toBC_layoutMap]
        refine (cself hD φ hwk).symm.trans ((hct k hk₀ hkf).trans ?_)
        exact BC.TypeDecl.fieldTypes_compat_of_args hD hd hlenτ.symm (by simp)
          (fun v hv => (hτs v hv).toLayout)
          (fun v hv => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
            exact (hgw u (hτs u hu)).toLayout)
          (fun j hj => by
            simp only [List.getElem_map]
            exact hg _ (hτs _ (List.getElem_mem hj))) k hkf hk'
      cases cons with
      | false =>
          simp only [Value.layoutMap, Bool.false_eq_true, ↓reduceIte, Value.WeakWellFormed]
          refine ⟨⟨T_d, hd, by simpa using hcons, hαlen, by simpa using hlenτ, hn, ?_⟩, hvs', ?_⟩
          · intro τf hτf
            subst hτf
            exact ⟨by simpa [BC.TypeDecl.fieldTypes] using hlenvs,
              hfc (BCL φ) (fun τ hτ => cself hD φ hτ) (fun τ hτ => wfL hD φ hτ)⟩
          · intro τ hτ
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
            exact wfL hD φ (hτs u hu)
      | true =>
          simp only [Value.layoutMap, ↓reduceIte, Value.WeakWellFormed]
          refine ⟨⟨T_d, hd, by simpa using hcons, hαlen, by simpa using hlenτ, hn, ?_⟩, hvs', ?_⟩
          · intro τf hτf
            subst hτf
            exact ⟨by simpa [BC.TypeDecl.fieldTypes] using hlenvs,
              hfc (BC.Value.substLifetimes φ)
                (fun τ hτ => BC.Compat.self_substLifetimes φ hD hτ.toL
                  (BC.Value.WellFormed.closed _ hτ))
                (fun τ hτ => BC.Value.WellFormed.substLifetimes φ hτ)⟩
          · intro τ hτ
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
            exact BC.Value.WellFormed.substLifetimes φ (hτs u hu)
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.layoutMap, Value.WeakWellFormed] at hw ⊢
          exact BC.Value.WellFormed.substLifetimes φ hw
      | some v =>
          simp only [Value.layoutMap, Value.WeakWellFormed] at hw ⊢
          obtain ⟨hct, hv, ht⟩ := hw
          refine ⟨?_, Value.WeakWellFormed.layoutMap hD φ hv,
            BC.Value.WellFormed.substLifetimes φ ht⟩
          unfold CompatType at hct ⊢
          rw [Value.toBC_layoutMap]
          exact (cself hD φ (hv.toBCWF hD)).symm.trans (hct.trans
            (BC.Compat.self_substLifetimes φ hD ht.toL (BC.Value.WellFormed.closed _ ht)))
  | ifThenElse s b v τ_i_0 τ =>
      simp only [Value.layoutMap, Value.WeakWellFormed]
      obtain ⟨hv, ht, hct, hc₀, ht₀⟩ := hw
      exact ⟨Value.WeakWellFormed.layoutMap hD φ hv, wfL hD φ ht, ctL hD φ hv ht hct,
        cpL hD φ ht₀ ht hc₀, wfL hD φ ht₀⟩
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.layoutMap, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hwτs, hwfn, f_d, hf, ⟨βs, κs, hκ, hsig⟩, hlτ, hfn₀, hwfn₀⟩ := hw
      have hwτs' : ∀ τ ∈ τs.map (BCL φ), BC.Value.WellFormed D Δ.toBC τ := by
        intro τ hτ
        obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
        exact wfL hD φ (hwτs τ₀ hτ₀)
      have hshape : (τs.map (BCL φ)).map BC.Value.shape = τs.map BC.Value.shape := by
        rw [List.map_map]
        exact List.map_congr_left fun τ hτ => (cself hD φ (hwτs τ hτ)).toShape.symm
      refine ⟨hwτs', wfL hD φ hwfn, f_d, hf, ⟨βs, κs, hκ, ?_⟩,
        by simpa only [List.length_map] using hlτ, cpL hD φ hwfn₀ hwfn hfn₀, wfL hD φ hwfn₀⟩
      refine BC.FunDecl.sig_compat_of_shape hD hf βs κs
        (by simpa only [List.length_map] using hlτ) (fun τ hτ => (hwτs' τ hτ).toLayout)
        (wfL hD φ hwfn) ?_
      rw [f_d.sig_shape βs βs κs κs hshape, BC.Compat.toShape hsig,
        (cself hD φ hwfn).toShape]
termination_by sizeOf v

theorem Values.WeakWellFormed.layoutMap {Δ : TyVarCtx} (hD : D.WellFormed)
    (φ : Lifetime → Lifetime) {vs : List Value}
    (hw : Values.WeakWellFormed D Δ vs) :
    Values.WeakWellFormed D Δ (vs.map (Value.layoutMap φ)) := by
  cases vs with
  | nil => trivial
  | cons v vs =>
      exact ⟨Value.WeakWellFormed.layoutMap hD φ hw.1,
        Values.WeakWellFormed.layoutMap hD φ hw.2⟩
termination_by sizeOf vs

end

/-! ### Environments -/

private theorem inv_mutLoan {φ : Lifetime → Lifetime} {v : Value} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.layoutMap φ = .mutLoan vis ℓ α₀ α τ_f τs) :
    ∃ τ_f' τs', v = .mutLoan vis ℓ α₀ α τ_f' τs' ∧ τ_f = BCL φ τ_f' ∧
      τs = τs'.map (BCL φ) := by
  cases v with
  | mutLoan vis' ℓ' α₀' α' τ_f' τs' =>
      simp only [Value.layoutMap, Value.mutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_f', τs', rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

private theorem inv_mutBorrow {φ : Lifetime → Lifetime} {v : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : v.layoutMap φ = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) :
    ∃ τ_p_0' τ_p' v_c', v = .mutBorrow ℓ α₀ α τ_p_0' τ_p' v_c' ∧ τ_p_0 = BCL φ τ_p_0' ∧
      τ_p = BCL φ τ_p' ∧ v_c = v_c'.layoutMap φ := by
  cases v with
  | mutBorrow ℓ' α₀' α' τ_p_0' τ_p' v_c' =>
      simp only [Value.layoutMap, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_p_0', τ_p', v_c', rfl, rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

private theorem inv_resBorrow {φ : Lifetime → Lifetime} {v : Value} {res : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.layoutMap φ = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) :
    ∃ τ_p' τs' τ_f_0' τ_f', v = .resBorrow res ℓ α₀ α τ_p' τs' β₀ β τ_f_0' τ_f' ∧
      τ_p = BCL φ τ_p' ∧ τs = τs'.map (BCL φ) ∧ τ_f_0 = BCL φ τ_f_0' ∧ τ_f = BCL φ τ_f' := by
  cases v with
  | resBorrow res' ℓ' α₀' α' τ_p' τs' β₀' β' τ_f_0' τ_f' =>
      simp only [Value.layoutMap, Value.resBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_p', τs', τ_f_0', τ_f', rfl, rfl, rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

private theorem inv_resLoan {φ : Lifetime → Lifetime} {v : Value} {res : Bool}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.layoutMap φ = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :
    ∃ τ_p' v_c' τ_f' τs', v = .resLoan res ℓ α₀ α τ_p' v_c' vis β₀ β τ_f' τs' ∧
      τ_p = BCL φ τ_p' ∧ v_c = v_c'.layoutMap φ ∧ τ_f = BCL φ τ_f' ∧
      τs = τs'.map (BCL φ) := by
  cases v with
  | resLoan res' ℓ' α₀' α' τ_p' v_c' vis' β₀' β' τ_f' τs' =>
      simp only [Value.layoutMap, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_p', v_c', τ_f', τs', rfl, rfl, rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

private theorem loanId_layoutMap (φ : Lifetime → Lifetime) (v : Value) :
    (v.layoutMap φ).loanId = v.loanId := by
  cases v with
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap, Value.loanId]
      | some w => simp [Value.layoutMap, Value.loanId]
  | _ => simp [Value.layoutMap, Value.loanId]

private theorem mutBorrowId_layoutMap (φ : Lifetime → Lifetime) (v : Value) :
    (v.layoutMap φ).mutBorrowId = v.mutBorrowId := by
  cases v with
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap, Value.mutBorrowId]
      | some w => simp [Value.layoutMap, Value.mutBorrowId]
  | _ => simp [Value.layoutMap, Value.mutBorrowId]

/-- The layout map keeps weak well-formedness of an environment, in the same context. -/
theorem Env.WeakWellFormed.layoutMap {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hs : Ω.WeakWellFormed D Δ Γ) :
    (Ω.layoutMap φ).WeakWellFormed D Δ Γ := by
  have hD := hs.declsWf
  refine ⟨hD, hs.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [Env.bindings_layoutMap] at hp
    obtain ⟨⟨b, v⟩, hv, rfl⟩ := List.mem_map.mp hp
    exact Value.WeakWellFormed.layoutMap hD φ (hs.bindingsWf (b, v) hv)
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, rfl⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨v₁, h₁, rfl⟩ := EnvRead.layoutMap_inv φ hr'
    rw [loanId_layoutMap] at hid hid'
    exact hs.loanUnique h₀ h₁ hid hid'
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, rfl⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨v₁, h₁, rfl⟩ := EnvRead.layoutMap_inv φ hr'
    rw [mutBorrowId_layoutMap] at hid hid'
    exact hs.borrowUnique h₀ h₁ hid hid'
  · intro π vis ℓ α₀ α tf ts hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨tf', ts', rfl, rfl, rfl⟩ := inv_mutLoan hv
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hb, hc⟩ := hs.mlToMb h₀
    have hb' := EnvRead.layoutMap φ hb
    simp only [Value.layoutMap] at hb'
    exact ⟨π_b, β₀, β, _, _, _, hb',
      cpL hD φ (hs.read h₀).1 (hs.read hb).2.2.1 hc⟩
  · intro π ℓ β₀ β tp₀ tp vc hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨tp₀', tp', vc', rfl, rfl, rfl, rfl⟩ := inv_mutBorrow hv
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl h₀
    have hl' := EnvRead.layoutMap φ hl
    simp only [Value.layoutMap] at hl'
    exact ⟨π_l, vis, α₀, α, _, _, hl',
      cpL hD φ (hs.read hl).1 (hs.read h₀).2.2.1 hc⟩
  · intro π vis ℓ A α tf ts hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨tf', ts', rfl, rfl, rfl⟩ := Value.layoutMap_eq_cyclicMutLoan hv
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hc⟩ := hs.cmlToCmb h₀
    have hb' := EnvRead.layoutMap φ hb
    simp only [Value.layoutMap] at hb'
    exact ⟨π_b, β, _, _, _, _, _, hb',
      ctL hD φ (hs.read hb).2.2.1 (hs.read h₀).1 hc⟩
  · intro π ℓ A β tp₀ tp tc₀ tc vc hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨tp₀', tp', tc₀', tc', vc', rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.layoutMap_eq_cyclicMutBorrow hv
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hs.cmbToCml h₀
    have hl' := EnvRead.layoutMap φ hl
    simp only [Value.layoutMap] at hl'
    exact ⟨π_l, vis, α, _, _, hl',
      ctL hD φ (hs.read h₀).2.2.1 (hs.read hl).1 hc⟩
  · intro π_l π_b res res_b vis ℓ α_l₀ α_b₀ α_b β_l₀ β_b₀ α_l β_b β_l
      p_l p_b f_l f_b₀ f_b ts_l ts_b vc hl hb
    obtain ⟨vl, hl₀, hvl⟩ := EnvRead.layoutMap_inv φ hl
    obtain ⟨vb, hb₀, hvb⟩ := EnvRead.layoutMap_inv φ hb
    obtain ⟨p_l', vc', f_l', ts_l', rfl, rfl, rfl, rfl, rfl⟩ := inv_resLoan hvl
    obtain ⟨p_b', ts_b', f_b₀', f_b', rfl, rfl, rfl, rfl, rfl⟩ := inv_resBorrow hvb
    exact cpL hD φ (hs.read hl₀).2.2.2.2.1 (hs.read hb₀).2.2.1 (hs.rlRbCompat hl₀ hb₀)
  · intro π_l π_b vis ℓ A β_l₀ β_b₀ β_l β_b f_l f_b₀ f_b p ts_l ts_b vc hl hb
    obtain ⟨vl, hl₀, hvl⟩ := EnvRead.layoutMap_inv φ hl
    obtain ⟨vb, hb₀, hvb⟩ := EnvRead.layoutMap_inv φ hb
    obtain ⟨f_l', ts_l', vc', rfl, rfl, rfl, rfl⟩ := Value.layoutMap_eq_cyclicResLoan hvl
    obtain ⟨f_b₀', f_b', p', ts_b', rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.layoutMap_eq_cyclicResBorrow hvb
    exact cpL hD φ (hs.read hl₀).2.1 (hs.read hb₀).2.1 (hs.crlCrbCompat hl₀ hb₀)

/-! ### Reorg-RenameHidden -/

private theorem lftSwap_invol (η η' : Lifetime) (x : Lifetime) :
    lftSwap η η' (lftSwap η η' x) = x := by
  by_cases hx : x = η
  · subst hx
    by_cases h : η' = x
    · simp [lftSwap, h]
    · simp [lftSwap, h]
  · by_cases hx' : x = η'
    · subst hx'
      simp [lftSwap, hx]
    · simp [lftSwap, hx, hx']

/-- Reorg-RenameHidden keeps the weak invariant: `σ_nl(Ω) = L_σ(σ(Ω))` for the swap `σ`, the
    renaming keeps it in `σ(Γ)` (`σ` fixes the frozen lifetimes: `η` is hidden or fresh and `η'`
    occurs nowhere in `Γ`), and the layout map keeps it in the same context. -/
theorem renameHidden_simInv {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env} {η η' : Lifetime}
    (hη : η ∈ Γ.hidden ∨ Γ.toLftCtx.fresh η) (hη' : η' ∉ Γ.lifetimes ∪ Ω.lifetimeSet)
    (hΓ' : LftCtx.IsSubst (lftSwap η η') Γ Γ') (hs : LLBC.SimInv D Δ Γ Ω) :
    LLBC.SimInv D Δ Γ' (Ω.substLifetimesNL (lftSwap η η')) := by
  have hfixes : ∀ α ∈ Γ.frozen, lftSwap η η' α = α := by
    intro α hα
    have hne : α ≠ η := by
      rintro rfl
      rcases hη with hh | hf
      · have h := Finset.mem_inter.mpr ⟨hh, hα⟩
        rw [Γ.hiddenFrozen] at h
        exact Finset.notMem_empty _ h
      · exact hf.2.1 hα
    have hne' : α ≠ η' := by
      rintro rfl
      exact hη' (Finset.mem_union_left _
        (BC.LftCtx.live_sub_lifetimes Γ.toLftCtx α (Γ.frozenLive hα)))
    simp [lftSwap, hne, hne']
  have hinj : Function.Injective (lftSwap η η') :=
    Function.LeftInverse.injective (lftSwap_invol η η')
  rw [Env.substLifetimesNL_eq_layoutMap (lftSwap_invol η η'), hΓ'.1]
  exact ⟨(hs.1.renameLifetimes _ (LftSubstCompat.of_injective hinj) hfixes hs.2).layoutMap _,
    (Env.ClosedCycles.renameLifetimes _ hs.2).layoutMap _⟩

/-! ### Conversion to LLBC -/

/-- Erasing lifetimes forgets the layout map, also under a type substitution. -/
theorem BCValue.eraseLifetimes_subst_layoutMap (φ : Lifetime → Lifetime)
    (σ : BC.Subst) (τ : BC.Value) :
    ((BCL φ τ).subst σ).eraseLifetimes = (τ.subst σ).eraseLifetimes := by
  induction τ using BC.Value.induct generalizing σ with
  | lit l => simp only [BCValue.layoutMap]
  | symbolic s l => simp only [BCValue.layoutMap]
  | var a => simp only [BCValue.layoutMap]
  | tuple τs ih =>
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.eraseLifetimes,
        BC.Value.mapOptLifetimes, List.map_map, Function.comp_def, BC.Value.tuple.injEq]
      exact List.map_congr_left (fun τ hτ => by
        simpa only [BC.Value.eraseLifetimes] using ih τ hτ σ)
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.eraseLifetimes] at ihp ihc ⊢
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.mapOptLifetimes, ihp, ihc]
  | shrBorrow α t ih =>
      simp only [BC.Value.eraseLifetimes] at ih ⊢
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.mapOptLifetimes, ih]
  | mutLoan α t ih =>
      simp only [BC.Value.eraseLifetimes] at ih ⊢
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.mapOptLifetimes, ih]
  | shrLoan α t ih =>
      simp only [BC.Value.eraseLifetimes] at ih ⊢
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.mapOptLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.eraseLifetimes] at ihp ihc ihf ⊢
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.mapOptLifetimes, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.eraseLifetimes] at ihp ihf ⊢
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.mapOptLifetimes, ihp, ihf]
  | box t ih =>
      simp only [BC.Value.eraseLifetimes] at ih ⊢
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.mapOptLifetimes, ih]
  | adt T αs τs ih =>
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.eraseLifetimes,
        BC.Value.mapOptLifetimes, List.map_map, Function.comp_def, BC.Value.adt.injEq,
        true_and]
      exact List.map_congr_left (fun τ hτ => by
        simpa only [BC.Value.eraseLifetimes] using ih τ hτ σ)
  | fnPtr n C τs t ihs ih =>
      simp only [BC.Value.eraseLifetimes] at ih
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.eraseLifetimes,
        BC.Value.mapOptLifetimes, List.map_map, Function.comp_def, BC.Value.fnPtr.injEq,
        true_and, and_true, ih]
      exact List.map_congr_left (fun τ hτ => by
        simpa only [BC.Value.eraseLifetimes] using ihs τ hτ σ.shift)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.eraseLifetimes] at ih₀ ih₁ ⊢
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.mapOptLifetimes, ih₀, ih₁]
  | bot t _ =>
      have h := BC.Value.eraseLifetimes_subst_substLifetimes φ σ t
      simp only [BC.Value.eraseLifetimes] at h ⊢
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.mapOptLifetimes, h]
  | cons T n τs υs _ ihυ =>
      simp only [BCValue.layoutMap, BC.Value.subst, BC.Value.eraseLifetimes,
        BC.Value.mapOptLifetimes, List.map_map, Function.comp_def, BC.Value.cons.injEq,
        true_and]
      refine ⟨List.map_congr_left (fun τ _ => by
          simpa only [BC.Value.eraseLifetimes] using
            BC.Value.eraseLifetimes_subst_substLifetimes φ σ τ),
        List.map_congr_left (fun υ hυ => by
          simpa only [BC.Value.eraseLifetimes] using ihυ υ hυ σ)⟩

private theorem layout_compatL {Δ : TyVarCtx} (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {τ : BC.Value} (hw : τ.WellFormed D Δ.toBC) (hΔc : Δ.TypesClosed) :
    BC.Compat D (τ.subst Δ.layoutSubst) ((BCL φ τ).subst Δ.layoutSubst) :=
  Call.compat_layout hD hw.toL.arityOk (cself hD φ hw)

private theorem layout_compatS {Δ : TyVarCtx} (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {τ : BC.Value} (hw : τ.WellFormed D Δ.toBC) (hΔc : Δ.TypesClosed) :
    BC.Compat D (τ.subst Δ.layoutSubst) ((τ.substLifetimes φ).subst Δ.layoutSubst) :=
  Call.compat_layout hD hw.toL.arityOk (bc_lifetime_compat hD φ hw)

/-- The layout map is invisible in LLBC. -/
theorem ToLLBC.layoutMap {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (hr : ToLLBC D Δ v w) (hD : D.WellFormed) (hm : v.MemoryWf D Δ) (φ : Lifetime → Lifetime)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ToLLBC D Δ (v.layoutMap φ) w := by
  induction hr with
  | ifThenElse hv hr ih =>
      subst hv
      simp only [Value.layoutMap]
      exact .ifThenElse rfl (ih (hm.read (.ifThenElse rfl rfl (.base rfl rfl))))
  | resBorrow hv hc hw =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.layoutMap]
      exact .resBorrow rfl ((layout_compatL hD φ ha.1 hΔc).symm.trans hc) rfl
  | cyclicResBorrow hv hc hw =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.layoutMap]
      exact .cyclicResBorrow rfl ((layout_compatL hD φ ha.1 hΔc).symm.trans hc) rfl
  | activatedResBorrow hv hr ih =>
      subst hv
      simp only [Value.layoutMap]
      exact .activatedResBorrow rfl (ih (hm.read (.activatedResBorrow rfl rfl (.base rfl rfl))))
  | activatedResLoan hv hr ih =>
      subst hv
      simp only [Value.layoutMap]
      exact .activatedResLoan rfl (ih (hm.read (.activatedResLoan rfl rfl (.base rfl rfl))))
  | ghost hv hr ih =>
      subst hv
      simp only [Value.layoutMap]
      exact .ghost rfl (ih (hm.read (.ghost rfl rfl (.base rfl rfl))))
  | resLoan hv hr hc hw ih =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.layoutMap]
      exact .resLoan rfl (ih (hm.read (.resLoan rfl rfl (.base rfl rfl))))
        ((layout_compatL hD φ ha.2.1 hΔc).symm.trans hc) rfl
  | cyclicResLoan hv hr hc hw ih =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.layoutMap]
      exact .cyclicResLoan rfl (ih (hm.read (.cyclicResLoan rfl rfl (.base rfl rfl))))
        ((layout_compatL hD φ ha.1 hΔc).symm.trans hc) rfl
  | fnPtr hv hτs hw =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      refine .fnPtr rfl ?_ rfl
      rw [hτs, List.map_map]
      apply List.map_congr_left
      intro τ _
      exact (BCValue.eraseLifetimes_subst_layoutMap φ _ τ).symm
  | lit hv hw =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      exact .lit rfl rfl
  | var hv hr ih =>
      subst hv
      simp only [Value.layoutMap]
      exact .var rfl (ih (hm.read (.var rfl rfl (.base rfl rfl))))
  | @tuple v w vs ws hv hw hlen hrs ih =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      rw [ToLLBC.cases_iff]
      refine ⟨ws, rfl, ?_⟩
      apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_map] using hlen)
      intro i hi hiw
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      have hmi := hm.read (.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl))
      simpa only [List.get_eq_getElem, List.getElem_map] using ih i hiv hmi
  | mutLoan hv hc hw =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .mutLoan rfl ((layout_compatL hD φ ha.1 hΔc).symm.trans hc) rfl
  | mutBorrow hv hr hw ih =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      exact .mutBorrow rfl (ih (hm.read (.derefMutBorrow rfl rfl (.base rfl rfl)))) rfl
  | deadMutBorrow hv hc hw =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      have ht := hm.root.layout.bcWf
      simp only [Value.toBC] at ht
      refine .deadMutBorrow rfl ?_ rfl
      simpa only [BCValue.layoutMap] using (layout_compatL hD φ ht hΔc).symm.trans hc
  | cyclicMutLoan hv hc hw =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .cyclicMutLoan rfl ((layout_compatL hD φ ha.1 hΔc).symm.trans hc) rfl
  | cyclicMutBorrow hv hc hr hw ih =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      have ht := hm.root.layout.bcWf
      simp only [Value.toBC] at ht
      refine .cyclicMutBorrow rfl ?_ (ih (hm.read (.cyclicMutBorrow rfl rfl (.base rfl rfl)))) rfl
      simpa only [BCValue.layoutMap] using (layout_compatL hD φ ht hΔc).symm.trans hc
  | virtualMutLoan hv hr ih =>
      subst hv
      simp only [Value.layoutMap]
      exact .virtualMutLoan rfl (ih (hm.read (.virtualMutLoan rfl rfl (.base rfl rfl))))
  | fakeMutLoan hv hr ih =>
      subst hv
      simp only [Value.layoutMap]
      exact .fakeMutLoan rfl (ih (hm.read (.fakeMutLoan rfl rfl (.base rfl rfl))))
  | shrLoan hv hr hw ih =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      exact .shrLoan rfl (ih (hm.read (.shrLoan rfl rfl (.base rfl rfl)))) rfl
  | shrBorrow hv hc hw =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .shrBorrow rfl ((layout_compatL hD φ ha.2 hΔc).symm.trans hc) rfl
  | deadShrBorrow hv hc hw =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      have ht := hm.root.layout.bcWf
      simp only [Value.toBC] at ht
      refine .deadShrBorrow rfl ?_ rfl
      simpa only [BCValue.layoutMap] using (layout_compatL hD φ ht hΔc).symm.trans hc
  | box hv hr hw ih =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      exact .box rfl (ih (hm.read (.derefBox rfl rfl (.base rfl rfl)))) rfl
  | @adt v w T tag cons αs ts ts_l vs ws ηs hv hlent hlenv hts hvs hw ih =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      have key : ∀ k (hkv : k < vs.length),
          ToLLBC D Δ (vs[k].layoutMap φ) (ws[k]'(hlenv ▸ hkv)) := by
        intro k hkv
        have hmi := hm.read (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl (.base rfl rfl))
        exact ih k hkv hmi
      cases cons with
      | false =>
          simp only [Value.layoutMap, Bool.false_eq_true, ↓reduceIte]
          refine .adt rfl (by simpa only [List.length_map] using hlent)
            (by simpa only [List.length_map] using hlenv) ?_ ?_ rfl
          · intro i hi
            have hit : i < ts.length := by simpa only [List.length_map] using hi
            simpa only [List.getElem_map] using
              (layout_compatL hD φ (ha.1 _ (List.getElem_mem hit)) hΔc).symm.trans (hts i hit)
          · intro k hk
            have hkv : k < vs.length := by simpa only [List.length_map] using hk
            simpa only [List.getElem_map] using key k hkv
      | true =>
          simp only [Value.layoutMap, ↓reduceIte]
          refine .adt rfl (by simpa only [List.length_map] using hlent)
            (by simpa only [List.length_map] using hlenv) ?_ ?_ rfl
          · intro i hi
            have hit : i < ts.length := by simpa only [List.length_map] using hi
            simpa only [List.getElem_map] using
              (layout_compatS hD φ (ha.1 _ (List.getElem_mem hit)) hΔc).symm.trans (hts i hit)
          · intro k hk
            have hkv : k < vs.length := by simpa only [List.length_map] using hk
            simpa only [List.getElem_map] using key k hkv
  | botNone hv hc hw =>
      subst hv; subst hw
      simp only [Value.layoutMap]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .botNone rfl ((layout_compatS hD φ ha.1 hΔc).symm.trans hc) rfl
  | botSome hv hr ih =>
      subst hv
      simp only [Value.layoutMap]
      exact .botSome rfl (ih (hm.read (.bot rfl rfl (.base rfl rfl))))

theorem Env.frames_layoutMap (φ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.layoutMap φ).frames = Ω.frames := by
  obtain ⟨es⟩ := Ω
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa [Env.layoutMap, Env.frames] using congrArg (List.cons true) ih
      | binding b v => simpa [Env.layoutMap, Env.frames] using congrArg (List.cons false) ih

theorem EnvToLLBC.layoutMap {Δ : TyVarCtx} {Ω_r : Env} {Ω_l : LLBC.Env}
    (hr : EnvToLLBC D Δ Ω_r Ω_l) (hm : ReorgMemory D Δ Ω_r) (φ : Lifetime → Lifetime)
    (hΔc : Δ.TypesClosed := by types_closed) :
    EnvToLLBC D Δ (Ω_r.layoutMap φ) Ω_l := by
  apply EnvToLLBC.of_frames_bindings
  · rw [Env.frames_layoutMap]
    exact hr.frames
  · have hb := hr.bindings
    rw [Env.bindings_layoutMap]
    apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_map] using hb.length_eq)
    intro i hi hi'
    have hiv : i < Ω_r.bindings.length := by simpa only [List.length_map] using hi
    obtain ⟨hbind, hvalue⟩ := hb.get hiv hi'
    have hmem : Ω_r.bindings[i].2.MemoryWf D Δ := hm.binding (List.getElem_mem hiv)
    simpa only [List.get_eq_getElem, List.getElem_map] using
      And.intro hbind (hvalue.layoutMap hm.declsWf hmem φ)

/-- Reorg-RenameHidden is invisible in LLBC: `σ_nl(Ω)` relates to the same LLBC environment,
    and its reads keep the memory facts. -/
theorem renameHidden_transfer {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {Ω_l : LLBC.Env}
    {η η' : Lifetime} (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hweak : Ω.WeakWellFormed D Δ Γ) :
    EnvToLLBC D Δ (Ω.substLifetimesNL (lftSwap η η')) Ω_l ∧
      ReorgMemory D Δ (Ω.substLifetimesNL (lftSwap η η')) := by
  have hD := hweak.declsWf
  have hΔc : Δ.TypesClosed := hweak.tyVarsWf.typesClosed
  rw [Env.substLifetimesNL_eq_layoutMap (lftSwap_invol η η')]
  refine ⟨(hEnv.substLifetimes hm _).layoutMap (hm.substLifetimes _) _, ?_⟩
  apply ReorgMemory.of_bindings hD
  intro b v hv
  rw [Env.bindings_layoutMap, Env.bindings_substLifetimes_eq] at hv
  obtain ⟨⟨b₁, v₁⟩, hv₁, he₁⟩ := List.mem_map.mp hv
  obtain ⟨⟨b₀, v₀⟩, hv₀, he₀⟩ := List.mem_map.mp hv₁
  cases he₀
  cases he₁
  exact Value.MemoryWf.of_weak hD hweak.tyVarsWf
    (((hweak.bindingsWf _ hv₀).renameLifetimes hD _).layoutMap hD _)

end BorrowCheck.LLBCA

end
