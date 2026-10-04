/-
  Symbolic expansion and the LLBC simulation (doc/Proofs/llbca.typ,
  Eval-Switch-Symbolic). Expansion only replaces Boolean symbolic views by
  Boolean singletons and hides literal tags, so it keeps every layout, every
  path, and every loan and borrow identifier; the LLBC image of a value does not
  depend on symbolic views. Hence the weak execution state and the conversion to
  LLBC are transported without any agreement between tags and the switched bit.
-/
module

public import BorrowCheck.LLBC.Proofs.Sim.SymbolicExpansion
public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
import all BorrowCheck.LLBCA.Proofs.RawRepresentation
import all BorrowCheck.LLBC.Proofs.Sim.SymbolicExpansion

@[expose] public section

namespace BorrowCheck.LLBCA.Expansion

open private repr_futures repr_loan_compat repr_shrLoan_compat
  from BorrowCheck.LLBCA.Proofs.RawRepresentation
open private adt_weak_compat from BorrowCheck.LLBC.Proofs.Sim.SymbolicExpansion

/-- Expansion keeps the instantiated layout of a well-formed type. -/
theorem layout {D : BC.DeclCtx} {Δ : TyVarCtx} {τ w : BC.Value}
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC)
    (h : BC.Compat D (τ.subst Δ.layoutSubst) w) (s : SymbolId) (b : Bool) :
    BC.Compat D ((τ.expand s b).subst Δ.layoutSubst) w := by
  have hc := BC.Value.compat_expand s b τ hw
  exact (Call.compat_subst hD hw.arityOk hc.symm).symm.trans h

/-- Untagging a Boolean literal keeps the layout of its BC view. -/
theorem lit_compat {D : BC.DeclCtx} {t : SymbolId} {l : Literal}
    (h : l.lit.isBool = true) :
    BC.Compat D (.symbolic t l.toBC) (.lit (.val l.lit)) := by
  obtain ⟨transparent, lit⟩ := l
  cases lit with
  | bool b' =>
      cases transparent with
      | true => exact .symbolic rfl (.refl rfl)
      | false =>
          refine .symbolic rfl ?_
          exact (BC.Compat.literalValue (lit := .bool b') rfl rfl).symm
  | u32 n => simp [BC.Literal.Val.isBool] at h
  | i32 n => simp [BC.Literal.Val.isBool] at h

/-- Expansion keeps a well-formed exact LLBC representation. -/
theorem toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ) (h : ToLLBC D Δ v w)
    (s : SymbolId) (b : Bool) : ToLLBC D Δ (v.expand s b) w := by
  induction h with
  | lit hv he =>
      subst hv
      rename_i q transparent lit
      rcases q with _ | ⟨t, vis⟩
      · simpa only [Value.expand] using ToLLBC.lit rfl he
      · cases vis with
        | false => simpa only [Value.expand] using ToLLBC.lit rfl he
        | true =>
            simp only [Value.expand]
            split
            · exact .lit rfl he
            · exact .lit rfl he
  | var hv hc ih =>
      subst hv
      simpa only [Value.expand] using ToLLBC.var rfl hc
  | tuple hv he hlen hchildren ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      refine .tuple rfl he ((List.length_map ..).trans hlen) ?_
      intro i hi
      simp only [List.getElem_map]
      exact ih i (by simpa using hi) (hw.mem (List.getElem_mem (by simpa using hi)))
  | mutLoan hv hc he =>
      subst hv
      rename_i vis ℓ α₀ α τ_f τ τs
      simp only [Value.WeakWellFormed] at hw
      cases vis with
      | true =>
          simp only [Value.expand]
          exact .mutLoan rfl hc he
      | false =>
          simp only [Value.expand]
          exact .mutLoan rfl (layout hD hw.1 hc s b) he
  | mutBorrow hv hc he ih =>
      subst hv
      rename_i v_c w w_c ℓ α₀ α τ_p
      simp only [Value.WeakWellFormed] at hw
      cases α with
      | none =>
          simp only [Value.expand]
          exact .mutBorrow rfl hc he
      | some α =>
          simp only [Value.expand]
          exact .mutBorrow rfl (ih hw.2.1) he
  | deadMutBorrowNone hv hc he =>
      subst hv
      rename_i α τ_p τ_c τ
      simp only [Value.WeakWellFormed] at hw
      cases α with
      | none =>
          simp only [Value.expand]
          exact .deadMutBorrowNone rfl hc he
      | some α =>
          have htype : (BC.Value.mutBorrow (some α) τ_p τ_c).WellFormed D Δ.toBC := by
            simp only [BC.Value.WellFormed]
            exact hw
          have hcompat := layout hD htype hc s b
          simp only [BC.Value.expand] at hcompat
          simp only [Value.expand]
          exact .deadMutBorrowNone rfl hcompat he
  | deadMutBorrowSome hv hc ih =>
      subst hv
      rename_i v₀ w α τ_p τ_c
      cases α with
      | none =>
          simp only [Value.expand]
          exact .deadMutBorrowSome rfl hc
      | some α =>
          simp only [Value.expand]
          exact .deadMutBorrowSome rfl hc
  | cyclicMutLoan hv hc he =>
      subst hv
      rename_i vis ℓ α τ_f τ τs
      simp only [Value.WeakWellFormed] at hw
      cases vis with
      | true =>
          simp only [Value.expand]
          exact .cyclicMutLoan rfl hc he
      | false =>
          simp only [Value.expand]
          exact .cyclicMutLoan rfl (layout hD hw.1 hc s b) he
  | cyclicMutBorrow hv ht hc he ih =>
      subst hv
      rename_i v_c w w_c ℓ α τ_p τ_c τ
      simp only [Value.WeakWellFormed] at hw
      cases α with
      | none =>
          simp only [Value.expand]
          exact .cyclicMutBorrow rfl ht hc he
      | some α =>
          have htype : (BC.Value.mutBorrow (some α) τ_p τ_c).WellFormed D Δ.toBC := by
            simp only [BC.Value.WellFormed]
            exact ⟨hw.1, hw.2.2.2⟩
          have hcompat := layout hD htype ht s b
          simp only [BC.Value.expand] at hcompat
          simp only [Value.expand]
          exact .cyclicMutBorrow rfl hcompat hc he
  | virtualMutLoan hv hc ih =>
      subst hv
      simpa only [Value.expand] using ToLLBC.virtualMutLoan rfl hc
  | fakeMutLoan hv hc ih =>
      subst hv
      simpa only [Value.expand] using ToLLBC.fakeMutLoan rfl hc
  | shrLoan hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .shrLoan rfl (ih hw) he
  | shrBorrow hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .shrBorrow rfl (layout hD hw.2.2 hc s b) he
  | deadShrBorrowNone hv hc he =>
      subst hv
      rename_i α τ τ'
      simp only [Value.WeakWellFormed] at hw
      have htype : (BC.Value.shrBorrow α τ).WellFormed D Δ.toBC := by
        simp only [BC.Value.WellFormed]
        exact hw
      have hcompat := layout hD htype hc s b
      simp only [BC.Value.expand] at hcompat
      simp only [Value.expand]
      exact .deadShrBorrowNone rfl hcompat he
  | deadShrBorrowSome hv hc ih =>
      subst hv
      simp only [Value.expand]
      exact .deadShrBorrowSome rfl hc
  | resBorrow hv hc he =>
      subst hv
      rename_i res ℓ α₀ α β₀ β τ_p τ_f τ τs
      simp only [Value.WeakWellFormed] at hw
      cases res with
      | true =>
          simp only [Value.expand]
          exact .resBorrow rfl hc he
      | false =>
          cases β with
          | none =>
              simp only [Value.expand]
              exact .resBorrow rfl hc he
          | some β =>
              simp only [Value.expand]
              exact .resBorrow rfl (layout hD hw.2.1 hc s b) he
  | activatedResBorrow hv hc ih =>
      subst hv
      simpa only [Value.expand] using ToLLBC.activatedResBorrow rfl hc
  | cyclicResBorrow hv hc he =>
      subst hv
      rename_i ℓ β₀ β τ_f τ_p τ τs
      simp only [Value.WeakWellFormed] at hw
      cases β with
      | none =>
          simp only [Value.expand]
          exact .cyclicResBorrow rfl hc he
      | some β =>
          simp only [Value.expand]
          exact .cyclicResBorrow rfl (layout hD hw.2.2.1 hc s b) he
  | resLoan hv hc ht he ih =>
      subst hv
      rename_i v_c w w_c res vis ℓ α₀ β₀ α β τ_p τ_f τ τs
      simp only [Value.WeakWellFormed] at hw
      cases res with
      | true =>
          simp only [Value.expand]
          exact .resLoan rfl (ih hw.1) ht he
      | false =>
          cases vis with
          | true =>
              simp only [Value.expand]
              exact .resLoan rfl hc ht he
          | false =>
              simp only [Value.expand]
              exact .resLoan rfl hc (layout hD hw.2.2.2.2.1 ht s b) he
  | activatedResLoan hv hc ih =>
      subst hv
      simpa only [Value.expand] using ToLLBC.activatedResLoan rfl hc
  | cyclicResLoan hv hc ht he ih =>
      subst hv
      rename_i v_c w w_c vis ℓ β₀ β τ_f τ τs
      simp only [Value.WeakWellFormed] at hw
      cases vis with
      | true =>
          simp only [Value.expand]
          exact .cyclicResLoan rfl hc ht he
      | false =>
          simp only [Value.expand]
          exact .cyclicResLoan rfl hc (layout hD hw.2.1 ht s b) he
  | box hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .box rfl (ih hw) he
  | adt hv htypes hvalues ht hc he ih =>
      subst hv
      rename_i T n cons αs ts ts' vs ws
      simp only [Value.WeakWellFormed] at hw
      cases cons with
      | false =>
          simp only [Value.expand]
          exact .adt rfl htypes hvalues ht hc he
      | true =>
          simp only [Value.expand]
          have hchildren : ∀ k (hk : k < (vs.map (Value.expand s b)).length),
              ToLLBC D Δ (vs.map (Value.expand s b))[k]
                (ws[k]'(by simpa only [← hvalues, List.length_map] using hk)) := by
            intro k hk
            simp only [List.getElem_map]
            exact ih k (by simpa using hk) (hw.2.1.mem (List.getElem_mem (by simpa using hk)))
          exact .adt rfl htypes ((List.length_map ..).trans hvalues) ht hchildren he
  | botNone hv hc he =>
      subst hv
      simpa only [Value.expand] using ToLLBC.botNone rfl hc he
  | botSome hv hc ih =>
      subst hv
      simpa only [Value.expand] using ToLLBC.botSome rfl hc
  | ifThenElse hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .ifThenElse rfl (ih hw.1)

/-- Expansion of the current frame keeps the exact LLBC image of every binding. -/
theorem envToLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {Ω_l : LLBC.Env}
    (hD : D.WellFormed) (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (h : EnvToLLBC D Δ Ω Ω_l) (s : SymbolId) (b : Bool) :
    EnvToLLBC D Δ (Ω.expand s b) Ω_l := by
  induction h with
  | empty he hl =>
      subst he
      exact .empty rfl hl
  | frame he hl h ih =>
      subst he
      simp only [Env.expand, Env.pushFrame, EnvElem.expandCurrent]
      exact .frame rfl hl h
  | binding he hl hv h ih =>
      subst he
      rename_i Ω' Ω_l Ω'_l binder v w
      have hrest : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ := by
        intro p hp
        exact hw p (by simpa [Env.bindings] using Or.inr hp)
      have htail := ih hrest
      simp only [Env.expand] at htail
      cases binder with
      | named x =>
          simp only [Env.expand, EnvElem.expandCurrent]
          apply EnvToLLBC.binding rfl hl ?_ htail
          exact toLLBC hD (hw (.named x, v) (by simp [Env.bindings])) hv s b
      | anon =>
          simp only [Env.expand, EnvElem.expandCurrent]
          exact EnvToLLBC.binding rfl hl hv htail

private theorem futures_weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ : BC.Value} {ts : List BC.Value} (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ.toBC ∧
      ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t) (s : SymbolId) (b : Bool) :
    ((τ.expand s b).WellFormed D Δ.toBC ∧
      ∀ t ∈ ts.map (BC.Value.expand s b),
        t.WellFormed D Δ.toBC ∧ BC.Compat D (τ.expand s b) t) ∧
    BC.Compat D (latestFuture τ ts)
      (latestFuture (τ.expand s b) (ts.map (BC.Value.expand s b))) := by
  apply repr_futures hD (BC.Value.compat_expand s b τ hw.1).symm ?_ hw
  intro t ht
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  exact (BC.Value.compat_expand s b τ hw.1).trans
    ((hw.2 t₀ ht₀).2.trans (BC.Value.compat_expand s b t₀ (hw.2 t₀ ht₀).1).symm)

mutual

/-- Expansion preserves the weak local checks and the layout of the BC view. -/
theorem weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (b : Bool) (v : Value) (hw : v.WeakWellFormed D Δ) :
    (v.expand s b).WeakWellFormed D Δ ∧
      BC.Compat D v.toBC (v.expand s b).toBC := by
  cases v with
  | lit q l =>
      rcases q with _ | ⟨t, vis⟩
      · simp only [Value.expand]
        exact ⟨hw, .refl rfl⟩
      · cases vis with
        | false =>
            simp only [Value.expand]
            exact ⟨hw, .refl rfl⟩
        | true =>
            simp only [Value.expand]
            split
            · rename_i h
              refine ⟨trivial, ?_⟩
              simp only [Value.toBC, Literal.toBC]
              exact lit_compat h.2
            · exact ⟨hw, .refl rfl⟩
  | var a v =>
      simp only [Value.expand]
      exact ⟨hw, .refl rfl⟩
  | tuple vs =>
      obtain ⟨hnew, hcomp⟩ := values_weak_compat hD s b vs hw
      simp only [Value.expand, Value.toBC]
      refine ⟨hnew, .tuple rfl rfl hcomp.length_eq ?_⟩
      intro i hi
      exact hcomp.get hi (by simpa only [← hcomp.length_eq] using hi)
  | box v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw
      simp only [Value.expand, Value.toBC]
      exact ⟨hnew, .box rfl rfl hcomp⟩
  | mutLoan vis ℓ α₀ α tf ts =>
      cases vis with
      | true =>
          simp only [Value.expand]
          exact ⟨hw, .refl rfl⟩
      | false =>
          obtain ⟨hnew, hcomp⟩ := futures_weak_compat hD hw s b
          simp only [Value.expand]
          exact ⟨hnew, by simpa only [Value.toBC] using hcomp⟩
  | cyclicMutLoan vis ℓ α tf ts =>
      cases vis with
      | true =>
          simp only [Value.expand]
          exact ⟨hw, .refl rfl⟩
      | false =>
          obtain ⟨hnew, hcomp⟩ := futures_weak_compat hD hw s b
          simp only [Value.expand]
          exact ⟨hnew, by simpa only [Value.toBC] using hcomp⟩
  | mutBorrow ℓ α₀ α tp v =>
      cases α with
      | none =>
          simp only [Value.expand]
          exact ⟨hw, .refl rfl⟩
      | some α =>
          obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw.2.1
          simp only [Value.expand, Value.toBC]
          exact ⟨⟨hcomp.symm.trans hw.1, hnew, hw.2.2⟩, .mutBorrow rfl rfl (.refl rfl) hcomp⟩
  | deadMutBorrow α tp tc ov =>
      cases α with
      | none =>
          simp only [Value.expand]
          exact ⟨hw, .refl rfl⟩
      | some α =>
          cases ov with
          | none =>
              have hc := (BC.Value.compat_expand s b tc hw.2.2).symm
              simp only [Value.expand, Value.toBC]
              exact ⟨⟨hw.1.trans hc, hw.2.1, (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩,
                .mutBorrow rfl rfl (.refl rfl) hc⟩
          | some v =>
              have hc := (BC.Value.compat_expand s b tc hw.2.2.2.2).symm
              have hcomp : BC.Compat D (.mutBorrow (some α) tp tc)
                  (.mutBorrow (some α) tp (tc.expand s b)) :=
                .mutBorrow rfl rfl (.refl rfl) hc
              simp only [Value.expand, Value.toBC]
              exact ⟨⟨hw.1.trans hc, hw.2.1.trans hcomp, hw.2.2.1, hw.2.2.2.1,
                (BC.Compat.wellFormed_iff hD hc).mp hw.2.2.2.2⟩, hcomp⟩
  | cyclicMutBorrow ℓ α tp tc v =>
      cases α with
      | none =>
          simp only [Value.expand]
          exact ⟨hw, .refl rfl⟩
      | some α =>
          have hc := (BC.Value.compat_expand s b tc hw.2.2.2.2).symm
          simp only [Value.expand, Value.toBC]
          exact ⟨⟨hw.1.trans hc, hw.2.1.trans hc, hw.2.2.1, hw.2.2.2.1,
            (BC.Compat.wellFormed_iff hD hc).mp hw.2.2.2.2⟩, .mutBorrow rfl rfl (.refl rfl) hc⟩
  | virtualMutLoan α₀ α v tf ts =>
      simp only [Value.expand]
      exact ⟨hw, .refl rfl⟩
  | fakeMutLoan α v =>
      simp only [Value.expand]
      exact ⟨hw, .refl rfl⟩
  | shrLoan vis ℓ α v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw
      simp only [Value.expand]
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_shrLoan_compat (α := α) (β := α) hcomp
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      have h₀ := (BC.Value.compat_expand s b τ₀ hw.2.1).symm
      have hc := (BC.Value.compat_expand s b τ hw.2.2).symm
      simp only [Value.expand, Value.toBC]
      exact ⟨⟨h₀.symm.trans (hw.1.trans hc),
        (BC.Compat.wellFormed_iff hD h₀).mp hw.2.1,
        (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩, .shrBorrow rfl rfl hc⟩
  | deadShrBorrow α τ ov =>
      cases ov with
      | none =>
          have hc := (BC.Value.compat_expand s b τ hw).symm
          simp only [Value.expand, Value.toBC]
          exact ⟨(BC.Compat.wellFormed_iff hD hc).mp hw, .shrBorrow rfl rfl hc⟩
      | some v =>
          have hc := (BC.Value.compat_expand s b τ hw.2.2).symm
          have hcomp : BC.Compat D (.shrBorrow α τ) (.shrBorrow α (τ.expand s b)) :=
            .shrBorrow rfl rfl hc
          simp only [Value.expand, Value.toBC]
          exact ⟨⟨hw.1.trans hcomp, hw.2.1, (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩,
            hcomp⟩
  | resLoan res ℓ α₀ α tp v vis β₀ β tf ts =>
      cases res with
      | true =>
          have hbc := hw.toBC
          obtain ⟨hc, hcp, hpf, hwp, hwf, hts⟩ := hw
          obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hc
          have hnew : (Value.resLoan true ℓ α₀ α tp (v.expand s b)
              vis β₀ β tf ts).WeakWellFormed D Δ :=
            ⟨hcurrent, hchild.symm.trans hcp, hpf, hwp, hwf, hts⟩
          simp only [Value.expand]
          refine ⟨hnew, BC.Compat.ofShape hbc hnew.toBC ?_⟩
          simpa only [Value.toBC, BC.Value.shape] using hchild.toShape
      | false =>
          cases vis with
          | true =>
              simp only [Value.expand]
              exact ⟨hw, .refl rfl⟩
          | false =>
              obtain ⟨hc, hcp, hpf, hwp, hwf, hts⟩ := hw
              have hf := (BC.Value.compat_expand s b tf hwf).symm
              obtain ⟨hfuture, hcomp⟩ := futures_weak_compat hD ⟨hwf, hts⟩ s b
              simp only [Value.expand]
              exact ⟨⟨hc, hcp, hpf.trans hf, hwp, hfuture⟩,
                by simpa only [Value.toBC] using hcomp⟩
  | resBorrow res ℓ α₀ α tp ts β₀ β tf =>
      cases res with
      | true =>
          simp only [Value.expand]
          exact ⟨hw, .refl rfl⟩
      | false =>
          cases β with
          | none =>
              simp only [Value.expand]
              exact ⟨hw, .refl rfl⟩
          | some β =>
              obtain ⟨hpf, hwp, hwf, hts⟩ := hw
              have hp := (BC.Value.compat_expand s b tp hwp).symm
              obtain ⟨hcurrent, hcomp⟩ := futures_weak_compat hD ⟨hwp, hts⟩ s b
              simp only [Value.expand, Value.toBC]
              exact ⟨⟨hp.symm.trans hpf, hcurrent.1, hwf, hcurrent.2⟩,
                .mutBorrow rfl rfl (.refl rfl) hcomp⟩
  | activatedResBorrow α tp β tf v =>
      simp only [Value.expand]
      exact ⟨hw, .refl rfl⟩
  | activatedResLoan α tp tc β tf v =>
      have hbc := hw.toBC
      have hsrc := hw.1
      simp only [BC.Value.WellFormed] at hsrc
      have hc := (BC.Value.compat_expand s b tc hsrc.2.2.2.1).symm
      have hnewBC : (BC.Value.resLoan α tp (tc.expand s b) β tf).WellFormed D Δ.toBC := by
        simp only [BC.Value.WellFormed]
        exact ⟨hsrc.1.trans hc, hsrc.2.1, hsrc.2.2.1,
          (BC.Compat.wellFormed_iff hD hc).mp hsrc.2.2.2.1, hsrc.2.2.2.2⟩
      have hnew : (Value.activatedResLoan α tp (tc.expand s b) β tf v).WeakWellFormed D Δ :=
        ⟨hnewBC, hw.2.1, hw.2.2⟩
      simp only [Value.expand]
      refine ⟨hnew, BC.Compat.ofShape hbc hnew.toBC ?_⟩
      simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  | cyclicResLoan vis ℓ β₀ β tf ts v =>
      cases vis with
      | true =>
          simp only [Value.expand]
          exact ⟨hw, .refl rfl⟩
      | false =>
          obtain ⟨hfuture, hcomp⟩ := futures_weak_compat hD hw.2 s b
          simp only [Value.expand]
          exact ⟨⟨hw.1, hfuture⟩, by simpa only [Value.toBC] using hcomp⟩
  | cyclicResBorrow ℓ β₀ β tf tp ts =>
      cases β with
      | none =>
          simp only [Value.expand]
          exact ⟨hw, .refl rfl⟩
      | some β =>
          have hp := (BC.Value.compat_expand s b tp hw.2.2.1).symm
          obtain ⟨hcurrent, hcomp⟩ := futures_weak_compat hD hw.2.2 s b
          simp only [Value.expand, Value.toBC]
          exact ⟨⟨hw.1.trans hp, hw.2.1, hcurrent⟩, .mutBorrow rfl rfl (.refl rfl) hcomp⟩
  | adt T n cons αs ts vs =>
      cases cons with
      | false =>
          simp only [Value.expand]
          exact ⟨hw, .refl rfl⟩
      | true =>
          obtain ⟨hnew, hcomp⟩ := values_weak_compat hD s b vs hw.2.1
          simp only [Value.expand]
          exact adt_weak_compat hD hw rfl (fun _ _ => .refl rfl) hnew hcomp
  | bot ov τ =>
      simp only [Value.expand]
      exact ⟨hw, .refl rfl⟩
  | ifThenElse symbol bit v τ =>
      obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.1
      have hc := (BC.Value.compat_expand s b τ hw.2.1).symm
      have hview : BC.Compat D (Value.ifThenElse symbol bit v τ).toBC v.toBC := by
        cases bit with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
            exact .ifThenElse rfl hw.2.2.symm (.refl rfl)
        | true =>
            simp only [Value.toBC, ↓reduceIte]
            exact .ifThenElse rfl (.refl rfl) hw.2.2.symm
      have hnewView : (Value.ifThenElse symbol bit (v.expand s b)
          (τ.expand s b)).WeakWellFormed D Δ :=
        ⟨hnew, (BC.Compat.wellFormed_iff hD hc).mp hw.2.1,
          hchild.symm.trans (hw.2.2.trans hc)⟩
      have hout : BC.Compat D (Value.ifThenElse symbol bit (v.expand s b)
          (τ.expand s b)).toBC (v.expand s b).toBC := by
        cases bit with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
            exact .ifThenElse rfl hnewView.2.2.symm (.refl rfl)
        | true =>
            simp only [Value.toBC, ↓reduceIte]
            exact .ifThenElse rfl (.refl rfl) hnewView.2.2.symm
      simp only [Value.expand]
      exact ⟨hnewView, hview.trans (hchild.trans hout.symm)⟩
termination_by sizeOf v

theorem values_weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (b : Bool) (vs : List Value) (hw : Values.WeakWellFormed D Δ vs) :
    Values.WeakWellFormed D Δ (vs.map (Value.expand s b)) ∧
      List.Forall₂ (BC.Compat D) (vs.map Value.toBC)
        ((vs.map (Value.expand s b)).map Value.toBC) := by
  cases vs with
  | nil => exact ⟨trivial, .nil⟩
  | cons v vs =>
      obtain ⟨hnew, hc⟩ := weak_compat hD s b v hw.1
      obtain ⟨hnews, hcs⟩ := values_weak_compat hD s b vs hw.2
      exact ⟨⟨hnew, hnews⟩, .cons hc hcs⟩
termination_by sizeOf vs

end

/-- Expansion keeps the observed head of every mutable link. -/
theorem heads {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hw : v.WeakWellFormed D Δ) (s : SymbolId) (b : Bool) :
    WeakHeads.loan v = WeakHeads.loan (v.expand s b) ∧
      WeakHeads.borrow v = WeakHeads.borrow (v.expand s b) := by
  cases v with
  | mutLoan vis ℓ α₀ α τ ts =>
      cases vis with
      | true => simp only [Value.expand]; trivial
      | false =>
          simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
            (BC.Value.compat_expand s b τ hw.1).toShape]
          trivial
  | cyclicMutLoan vis ℓ α τ ts =>
      cases vis with
      | true => simp only [Value.expand]; trivial
      | false =>
          simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
            (BC.Value.compat_expand s b τ hw.1).toShape]
          trivial
  | mutBorrow ℓ α₀ α τ v =>
      cases α with
      | none => simp only [Value.expand]; trivial
      | some α =>
          simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow]
          trivial
  | cyclicMutBorrow ℓ α tp tc v =>
      cases α with
      | none => simp only [Value.expand]; trivial
      | some α =>
          simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow]
          trivial
  | resBorrow res ℓ α₀ α τ ts β₀ β tf =>
      cases res with
      | true => simp only [Value.expand]; trivial
      | false =>
          cases β with
          | none => simp only [Value.expand]; trivial
          | some β =>
              simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
                (BC.Value.compat_expand s b τ hw.2.1).toShape]
              trivial
  | cyclicResBorrow ℓ β₀ β tf τ ts =>
      cases β with
      | none => simp only [Value.expand]; trivial
      | some β =>
          simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
            (BC.Value.compat_expand s b τ hw.2.2.1).toShape]
          trivial
  | resLoan res ℓ α₀ α tp v vis β₀ β τ ts =>
      cases res with
      | true =>
          simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow]
          trivial
      | false =>
          cases vis with
          | true => simp only [Value.expand]; trivial
          | false =>
              simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
                (BC.Value.compat_expand s b τ hw.2.2.2.2.1).toShape]
              trivial
  | cyclicResLoan vis ℓ β₀ β τ ts v =>
      cases vis with
      | true => simp only [Value.expand]; trivial
      | false =>
          simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
            (BC.Value.compat_expand s b τ hw.2.1).toShape]
          trivial
  | lit q l =>
      rcases q with _ | ⟨t, vis⟩
      · simp only [Value.expand]; trivial
      · cases vis with
        | false => simp only [Value.expand]; trivial
        | true =>
            simp only [Value.expand]
            split
            · trivial
            · trivial
  | deadMutBorrow α tp tc ov =>
      cases α with
      | none => simp only [Value.expand]; trivial
      | some α => simp only [Value.expand]; trivial
  | adt T n cons αs ts vs =>
      cases cons with
      | false => simp only [Value.expand]; trivial
      | true => simp only [Value.expand]; trivial
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand]
      trivial

/-- Expansion keeps the weak well-formedness of the execution state. -/
theorem env_weakWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Ω.WeakWellFormed D Δ Γ) (s : SymbolId) (b : Bool) :
    (Ω.expand s b).WeakWellFormed D Δ Γ := by
  have hbindings : ∀ p ∈ (Ω.expand s b).bindings, p.2.WeakWellFormed D Δ := by
    intro p hp
    obtain ⟨q, hq, _, hp'⟩ := Env.mem_bindings_expand hp
    rcases hp' with hp' | hp'
    · rw [hp']
      exact (weak_compat hw.declsWf s b q.2 (hw.bindingsWf q hq)).1
    · rw [hp']
      exact hw.bindingsWf q hq
  apply hw.relocate_heads hbindings (fun π ρ => π = ρ)
  · intro π v hr _
    obtain ⟨x, hx, hxv⟩ := EnvRead.expand (s := s) (c := b) hr
    rcases hxv with hxv | hxv
    · rw [hxv] at hx
      exact ⟨π, v.expand s b, hx, rfl, heads (hw.read hr) s b⟩
    · rw [hxv] at hx
      exact ⟨π, v, hx, rfl, rfl, rfl⟩
  · intro ρ w hr _
    obtain ⟨y, hy, hxy⟩ := EnvRead.of_expand hr
    rcases hxy with hxy | hxy
    · rw [hxy]
      exact ⟨ρ, y, hy, rfl, heads (hw.read hy) s b⟩
    · rw [hxy]
      exact ⟨ρ, y, hy, rfl, rfl, rfl⟩
  · intro π ρ ρ' v v' he he' _ _ _ _
    exact he'.symm.trans he

end BorrowCheck.LLBCA.Expansion
