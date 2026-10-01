module

public import BorrowCheck.LLBC.Proofs.Sim.Representation
public import BorrowCheck.LLBC.Proofs.Sim.WeakRelocation
import all BorrowCheck.LLBCA.Proofs.RawRepresentation

@[expose] public section

namespace BorrowCheck.LLBCA.SymbolicExpansion

open private repr_futures repr_loan_compat repr_shrLoan_compat repr_bot_compat repr_adt_fold
  from BorrowCheck.LLBCA.Proofs.RawRepresentation

/-- Selecting compatible Boolean views preserves the uninstantiated layout.
    Constructor layout arguments and bottom annotations are not traversed. -/
theorem metadata_compat {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (symbol : BC.SymbolId) (b : Bool) (v : BC.Value)
    (hw : v.WellFormed D δ) :
    BC.Compat D (v.expandSymb symbol b) v := by
  revert hw
  apply BC.Value.rec
    (motive_1 := fun v => v.WellFormed D δ →
      BC.Compat D (v.expandSymb symbol b) v)
    (motive_2 := fun vs => ∀ i (hi : i < vs.length),
      vs[i].WellFormed D δ → BC.Compat D (vs[i].expandSymb symbol b) vs[i])
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [BC.Value.expandSymb]
    exact .refl rfl
  case tuple =>
    intro vs ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb]
    refine .tuple rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw _ (List.getElem_mem (by simpa using hi)))
  case mutBorrow =>
    intro α p c ihp ihc hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb]
    exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  case shrBorrow =>
    intro α v ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb]
    exact .shrBorrow rfl rfl (ih hw)
  case mutLoan =>
    intro α v ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb]
    exact (BC.Compat.mutLoan rfl (ih hw)).trans
      (BC.Compat.mutLoan rfl (.refl rfl)).symm
  case shrLoan =>
    intro α v ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb]
    exact (BC.Compat.shrLoan rfl (ih hw)).trans
      (BC.Compat.shrLoan rfl (.refl rfl)).symm
  case resBorrow =>
    intro α p β f ihp ihf hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb]
    exact (BC.Compat.resBorrow rfl
      (.mutBorrow rfl rfl (ihf hw.2.2) (ihp hw.2.1))).trans
      (BC.Compat.resBorrow rfl (.refl rfl)).symm
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb]
    have hp := ihp hw.2.2.1
    have hc := ihc hw.2.2.2.1
    have hf := ihf hw.2.2.2.2
    exact (BC.Compat.resLoan rfl
      (hp.trans (hw.1.trans hc.symm))
      (hc.trans (hw.1.symm.trans (hw.2.1.trans hf.symm))) hc).trans
      (BC.Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) (.refl rfl)).symm
  case box =>
    intro v ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb]
    exact .box rfl rfl (ih hw)
  case adt =>
    intro T αs vs ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.expandSymb]
    refine .adt rfl rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw.2 _ (List.getElem_mem (by simpa using hi)))
  case cons =>
    intro T n ts vs iht ihv hw
    simp only [BC.Value.expandSymb]
    obtain ⟨hargs, ⟨T_d, hd, hτ, hn, hf, hfields⟩, hwfields⟩ :=
      BC.Value.WellFormed.cons_iff.mp hw
    have hold : BC.Compat D (.cons T n ts vs)
        (.adt T (List.replicate T_d.lifetimes.length none) ts) := by
      refine .consAdt rfl rfl hd (by simp) rfl (fun j hj => .refl rfl) hn rfl hf.symm ?_
      intro j hj
      exact (hfields j (by omega) hj).symm
    have hnew : BC.Compat D (.cons T n ts (vs.map (BC.Value.expandSymb symbol b)))
        (.adt T (List.replicate T_d.lifetimes.length none) ts) := by
      refine .consAdt rfl rfl hd (by simp) rfl (fun j hj => .refl rfl)
        hn rfl ((List.length_map ..).trans hf.symm) ?_
      intro j hj
      simp only [List.getElem_map]
      exact (ihv j (by simpa using hj)
        (hwfields _ (List.getElem_mem (by simpa using hj)))).trans
        (hfields j (by simpa only [hf, List.length_map] using hj)
          (by simpa using hj)).symm
    exact hnew.trans hold.symm
  case ifThenElse =>
    intro s left right ihl ihr hw
    simp only [BC.Value.WellFormed] at hw
    have hl := ihl hw.2.1
    have hr := ihr hw.2.2
    by_cases hs : symbol = s
    · subst s
      cases b with
      | false =>
          simp only [BC.Value.expandSymb, ↓reduceIte, Bool.false_eq_true]
          exact hr.trans (BC.Compat.ifThenElse rfl hw.1 (.refl rfl)).symm
      | true =>
          simp only [BC.Value.expandSymb, ↓reduceIte]
          exact hl.trans (BC.Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm
    · simp only [BC.Value.expandSymb, hs, ↓reduceIte]
      exact .ifThenElse rfl
        (hl.trans (BC.Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm)
        (hr.trans (BC.Compat.ifThenElse rfl hw.1 (.refl rfl)).symm)
  case nil =>
    intro i hi
    simp at hi
  case cons =>
    intro v vs ih iht i hi hw
    cases i with
    | zero => exact ih hw
    | succ i => exact iht i (by simpa using hi) hw

/-- Instantiate the compatible layouts, rather than commuting instantiation
    with expansion (which need not commute on type-variable images). -/
theorem metadata_layout {D : BC.DeclCtx} {Δ : TyVarCtx} {τ w : BC.Value}
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC)
    (h : BC.Compat D (τ.subst Δ.layoutSubst) w) (s : SymbolId) (b : Bool) :
    BC.Compat D ((τ.expandSymb s b).subst Δ.layoutSubst) w := by
  have hc := metadata_compat s b τ hw
  exact (Call.compat_subst hD hw.arityOk hc.symm).symm.trans h

/-- Runtime expansion retains the actual payload, independently of its stored
    conditional bit, and therefore retains the exact raw LLBC representation. -/
theorem toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ) (h : ToLLBC D Δ v w)
    (s : SymbolId) (b : Bool) : ToLLBC D Δ (v.expandSymb s b) w := by
  induction h with
  | lit hv he =>
      subst hv
      simpa only [Value.expandSymb] using ToLLBC.lit rfl he
  | var hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨τ, hlookup, hτ, hcompat, hchild⟩ := hw
      simpa only [Value.expandSymb] using ToLLBC.var rfl (ih hchild)
  | tuple hv he hlen hchildren ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      refine .tuple rfl he ((List.length_map ..).trans hlen) ?_
      intro i hi
      simp only [List.getElem_map]
      exact ih i (by simpa using hi) (hw.mem (List.getElem_mem (by simpa using hi)))
  | mutLoan hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .mutLoan rfl (metadata_layout hD hw.1 hc s b) he
  | mutBorrow hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .mutBorrow rfl (ih hw.2.1) he
  | deadMutBorrowNone hv hc he =>
      subst hv
      rename_i α τ_p τ_c τ
      simp only [Value.WeakWellFormed] at hw
      have htype : (BC.Value.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC := by
        simp only [BC.Value.WellFormed]
        exact hw
      have hcompat := metadata_layout hD htype hc s b
      simp only [BC.Value.expandSymb] at hcompat
      simp only [Value.expandSymb]
      exact .deadMutBorrowNone rfl hcompat he
  | deadMutBorrowSome hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .deadMutBorrowSome rfl (ih hw.2.2.1)
  | cyclicMutLoan hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .cyclicMutLoan rfl (metadata_layout hD hw.1 hc s b) he
  | cyclicMutBorrow hv ht hc he ih =>
      subst hv
      rename_i v_c w w_c ℓ α τ_p τ_c τ
      simp only [Value.WeakWellFormed] at hw
      have htype : (BC.Value.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC := by
        simp only [BC.Value.WellFormed]
        exact ⟨hw.1, hw.2.2.2⟩
      have hcompat := metadata_layout hD htype ht s b
      simp only [BC.Value.expandSymb] at hcompat
      simp only [Value.expandSymb]
      exact .cyclicMutBorrow rfl hcompat (ih hw.2.2.1) he
  | virtualMutLoan hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .virtualMutLoan rfl (ih hw.1)
  | fakeMutLoan hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .fakeMutLoan rfl (ih hw)
  | shrLoan hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .shrLoan rfl (ih hw) he
  | shrBorrow hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .shrBorrow rfl (metadata_layout hD hw.2.2 hc s b) he
  | deadShrBorrowNone hv hc he =>
      subst hv
      rename_i α τ τ'
      simp only [Value.WeakWellFormed] at hw
      have htype : (BC.Value.shrBorrow α τ).WellFormed D Δ.toBC := by
        simp only [BC.Value.WellFormed]
        exact hw
      have hcompat := metadata_layout hD htype hc s b
      simp only [BC.Value.expandSymb] at hcompat
      simp only [Value.expandSymb]
      exact .deadShrBorrowNone rfl hcompat he
  | deadShrBorrowSome hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .deadShrBorrowSome rfl (ih hw.2.1)
  | resBorrow hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .resBorrow rfl (metadata_layout hD hw.2.1 hc s b) he
  | activatedResBorrow hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .activatedResBorrow rfl (ih hw.2.1)
  | cyclicResBorrow hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .cyclicResBorrow rfl (metadata_layout hD hw.2.2.1 hc s b) he
  | resLoan hv hc ht he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .resLoan rfl (ih hw.1) (metadata_layout hD hw.2.2.2.2.1 ht s b) he
  | activatedResLoan hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .activatedResLoan rfl (ih hw.2.1)
  | cyclicResLoan hv hc ht he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .cyclicResLoan rfl (ih hw.1) (metadata_layout hD hw.2.1 ht s b) he
  | box hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .box rfl (ih hw) he
  | adt hv htypes hvalues ht hc he ih =>
      subst hv
      rename_i T n cons αs ts ts' vs ws
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      have hchildren : ∀ k (hk : k < (vs.map (Value.expandSymb s b)).length),
          ToLLBC D Δ (vs.map (Value.expandSymb s b))[k]
            (ws[k]'(by simpa only [← hvalues, List.length_map] using hk)) := by
        intro k hk
        simp only [List.getElem_map]
        exact ih k (by simpa using hk) (hw.2.1.mem (List.getElem_mem (by simpa using hk)))
      cases cons with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine .adt rfl ((List.length_map ..).trans htypes)
            ((List.length_map ..).trans hvalues) ?_ hchildren he
          intro j hj
          simp only [List.getElem_map]
          exact metadata_layout hD (hw.2.2 _ (List.getElem_mem (by simpa using hj)))
            (ht j (by simpa using hj)) s b
      | true =>
          simp only [↓reduceIte]
          exact .adt rfl htypes ((List.length_map ..).trans hvalues) ht hchildren he
  | botNone hv hc he =>
      subst hv
      simpa only [Value.expandSymb] using ToLLBC.botNone rfl hc he
  | botSome hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      exact .botSome rfl (ih hw.2.1)
  | symbolic hv he =>
      subst hv
      simpa only [Value.expandSymb] using ToLLBC.symbolic rfl he
  | ifThenElse hv hc ih =>
      subst hv
      rename_i symbol bit payload τ
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandSymb]
      split
      · exact ih hw.1
      · exact .ifThenElse rfl (ih hw.1)

/-- Expansion changes neither frames nor binders and retains every converted
    binding's exact LLBC value. -/
theorem envToLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {Ω_l : LLBC.Env}
    (hD : D.WellFormed) (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (h : EnvToLLBC D Δ Ω Ω_l) (s : SymbolId) (b : Bool) :
    EnvToLLBC D Δ (Ω.expandSymb s b) Ω_l := by
  induction h with
  | empty he hl =>
      subst he
      exact .empty rfl hl
  | frame he hl h ih =>
      subst he
      apply EnvToLLBC.frame rfl hl
      apply ih
      intro p hp
      exact hw p hp
  | binding he hl hv h ih =>
      subst he
      rename_i binder v w
      apply EnvToLLBC.binding rfl hl
      · apply toLLBC hD ?_ hv s b
        exact hw (binder, v) (by simp [Env.bindings])
      · apply ih
        intro p hp
        exact hw p (by simpa [Env.bindings] using Or.inr hp)

private theorem futures_weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ : BC.Value} {ts : List BC.Value} (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ.toBC ∧
      ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t) (s : SymbolId) (b : Bool) :
    ((τ.expandSymb s b).WellFormed D Δ.toBC ∧
      ∀ t ∈ ts.map (BC.Value.expandSymb s b),
        t.WellFormed D Δ.toBC ∧ BC.Compat D (τ.expandSymb s b) t) ∧
    BC.Compat D (latestFuture τ ts)
      (latestFuture (τ.expandSymb s b) (ts.map (BC.Value.expandSymb s b))) := by
  apply repr_futures hD (metadata_compat s b τ hw.1).symm ?_ hw
  intro t ht
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  exact (metadata_compat s b τ hw.1).trans
    ((hw.2 t₀ ht₀).2.trans (metadata_compat s b t₀ (hw.2 t₀ ht₀).1).symm)

private theorem adt_weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
    {ts ts' : List BC.Value} {vs ws : List Value}
    (hD : D.WellFormed) (hw : (Value.adt T n cons αs ts vs).WeakWellFormed D Δ)
    (hlen : ts.length = ts'.length)
    (hargs : ∀ i (hi : i < ts.length), BC.Compat D ts[i] ts'[i])
    (hchildren : Values.WeakWellFormed D Δ ws)
    (hcomp : List.Forall₂ (BC.Compat D) (vs.map Value.toBC) (ws.map Value.toBC)) :
    (Value.adt T n cons αs ts' ws).WeakWellFormed D Δ ∧
      BC.Compat D (Value.adt T n cons αs ts vs).toBC
        (Value.adt T n cons αs ts' ws).toBC := by
  obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hf⟩, hvs, hargsWf⟩ := hw
  have hchoose : (αs.getD (List.replicate Td.lifetimes.length none)).length =
      Td.lifetimes.length := by
    cases αs with
    | none => simp
    | some αs => exact hα αs rfl
  have hheader : BC.Compat D
      (.adt T (αs.getD (List.replicate Td.lifetimes.length none)) ts)
      (.adt T (αs.getD (List.replicate Td.lifetimes.length none)) ts') :=
    .adt rfl rfl rfl hlen hargs
  have hheaderSrc : BC.Value.WellFormed D Δ.toBC
      (.adt T (αs.getD (List.replicate Td.lifetimes.length none)) ts) :=
    BC.Value.WellFormed.adt_iff.mpr ⟨⟨Td, hd, hchoose.symm, ht.symm⟩, hargsWf⟩
  have hheaderWf := (BC.Compat.wellFormed_iff hD hheader).mp hheaderSrc
  have hshapes : ts.map BC.Value.shape = ts'.map BC.Value.shape := by
    have hs := hheader.toShape
    simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using hs
  have hnew : (Value.adt T n cons αs ts' ws).WeakWellFormed D Δ := by
    refine ⟨⟨Td, hd, hshape, hα, hlen.symm.trans ht, hn, ?_⟩, hchildren,
      (BC.Value.WellFormed.adt_iff.mp hheaderWf).2⟩
    dsimp only
    intro fields he
    subst fields
    obtain ⟨hlenf, hf⟩ := hf _ rfl
    have hlenf' :
        (Td.fieldTypes n (αs.getD (List.replicate Td.lifetimes.length none)) ts).length =
        (Td.fieldTypes n (αs.getD (List.replicate Td.lifetimes.length none)) ts').length := by
      simp [BC.TypeDecl.fieldTypes]
    have hlenv : vs.length = ws.length := by simpa using hcomp.length_eq
    refine ⟨by omega, ?_⟩
    intro i hi hif
    have hiv : i < vs.length := by omega
    have hif' : i < (Td.fieldTypes n
        (αs.getD (List.replicate Td.lifetimes.length none)) ts).length := by omega
    have hfield := BC.TypeDecl.fieldTypes_compat hD hd hheaderSrc hheaderWf hshapes i hif' hif
    have hchild := hcomp.get (by simpa using hiv) (by simpa using hi)
    simp only [List.get_eq_getElem, List.getElem_map] at hchild
    exact hchild.symm.trans ((hf i hiv hif').trans hfield)
  have hold : (Value.adt T n cons αs ts vs).WeakWellFormed D Δ :=
    ⟨⟨Td, hd, hshape, hα, ht, hn, hf⟩, hvs, hargsWf⟩
  exact ⟨hnew, (repr_adt_fold hd hold).trans (hheader.trans (repr_adt_fold hd hnew).symm)⟩

mutual

/-- Expansion preserves the original weak local checks and the canonical BC
    view's compatibility, even where a variable or bottom annotation is kept. -/
theorem weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (b : Bool) (v : Value) (hw : v.WeakWellFormed D Δ) :
    (v.expandSymb s b).WeakWellFormed D Δ ∧
      BC.Compat D v.toBC (v.expandSymb s b).toBC := by
  cases v with
  | lit lv | symbolic symbol lv =>
      simp only [Value.expandSymb]
      exact ⟨hw, .refl rfl⟩
  | var a v =>
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hv
      simp only [Value.expandSymb, Value.toBC]
      exact ⟨⟨τ, hl, ht, hcomp.symm.trans hc, hnew⟩, .refl rfl⟩
  | tuple vs =>
      obtain ⟨hnew, hcomp⟩ := values_weak_compat hD s b vs hw
      simp only [Value.expandSymb, Value.toBC]
      refine ⟨hnew, .tuple rfl rfl hcomp.length_eq ?_⟩
      intro i hi
      exact hcomp.get hi (by simpa only [← hcomp.length_eq] using hi)
  | box v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw
      simp only [Value.expandSymb, Value.toBC]
      exact ⟨hnew, .box rfl rfl hcomp⟩
  | mutLoan vis ℓ α₀ α tf ts =>
      obtain ⟨hnew, hcomp⟩ := futures_weak_compat hD hw s b
      simp only [Value.expandSymb]
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using
          repr_loan_compat (α := some α) (β := some α) hcomp
  | cyclicMutLoan vis ℓ α tf ts =>
      obtain ⟨hnew, hcomp⟩ := futures_weak_compat hD hw s b
      simp only [Value.expandSymb]
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_loan_compat (α := α) (β := α) hcomp
  | mutBorrow ℓ α₀ α tp v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw.2.1
      have hp := (metadata_compat s b tp hw.2.2).symm
      simp only [Value.expandSymb, Value.toBC]
      exact ⟨⟨hcomp.symm.trans (hw.1.trans hp), hnew,
        (BC.Compat.wellFormed_iff hD hp).mp hw.2.2⟩, .mutBorrow rfl rfl hp hcomp⟩
  | deadMutBorrow α tp tc ov =>
      cases ov with
      | none =>
          have hp := (metadata_compat s b tp hw.2.1).symm
          have hc := (metadata_compat s b tc hw.2.2).symm
          simp only [Value.expandSymb, Value.toBC]
          exact ⟨⟨hp.symm.trans (hw.1.trans hc),
            (BC.Compat.wellFormed_iff hD hp).mp hw.2.1,
            (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩, .mutBorrow rfl rfl hp hc⟩
      | some v =>
          have hp := (metadata_compat s b tp hw.2.2.2.1).symm
          have hc := (metadata_compat s b tc hw.2.2.2.2).symm
          have hcomp : BC.Compat D (.mutBorrow α tp tc)
              (.mutBorrow α (tp.expandSymb s b) (tc.expandSymb s b)) :=
            .mutBorrow rfl rfl hp hc
          obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.2.2.1
          simp only [Value.expandSymb, Value.toBC]
          exact ⟨⟨hp.symm.trans (hw.1.trans hc),
            hchild.symm.trans (hw.2.1.trans hcomp), hnew,
            (BC.Compat.wellFormed_iff hD hp).mp hw.2.2.2.1,
            (BC.Compat.wellFormed_iff hD hc).mp hw.2.2.2.2⟩, hcomp⟩
  | cyclicMutBorrow ℓ α tp tc v =>
      have hp := (metadata_compat s b tp hw.2.2.2.1).symm
      have hc := (metadata_compat s b tc hw.2.2.2.2).symm
      obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.2.2.1
      simp only [Value.expandSymb, Value.toBC]
      exact ⟨⟨hp.symm.trans (hw.1.trans hc), hchild.symm.trans (hw.2.1.trans hc),
        hnew, (BC.Compat.wellFormed_iff hD hp).mp hw.2.2.2.1,
        (BC.Compat.wellFormed_iff hD hc).mp hw.2.2.2.2⟩, .mutBorrow rfl rfl hp hc⟩
  | virtualMutLoan α₀ α v tf ts =>
      obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.1
      have hc := (metadata_compat s b tf hw.2.2.1).symm
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat hD hw.2.2 s b
      simp only [Value.expandSymb, Value.toBC]
      exact ⟨⟨hnew, hchild.symm.trans (hw.2.1.trans hc), hfuture⟩,
        repr_loan_compat hcomp⟩
  | fakeMutLoan α v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw
      simp only [Value.expandSymb, Value.toBC]
      exact ⟨hnew, repr_loan_compat hcomp⟩
  | shrLoan vis ℓ α v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw
      simp only [Value.expandSymb]
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_shrLoan_compat (α := α) (β := α) hcomp
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      have h₀ := (metadata_compat s b τ₀ hw.2.1).symm
      have hc := (metadata_compat s b τ hw.2.2).symm
      simp only [Value.expandSymb, Value.toBC]
      exact ⟨⟨h₀.symm.trans (hw.1.trans hc),
        (BC.Compat.wellFormed_iff hD h₀).mp hw.2.1,
        (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩, .shrBorrow rfl rfl hc⟩
  | deadShrBorrow α τ ov =>
      cases ov with
      | none =>
          have hc := (metadata_compat s b τ hw).symm
          simp only [Value.expandSymb, Value.toBC]
          exact ⟨(BC.Compat.wellFormed_iff hD hc).mp hw, .shrBorrow rfl rfl hc⟩
      | some v =>
          have hc := (metadata_compat s b τ hw.2.2).symm
          have hcomp : BC.Compat D (.shrBorrow α τ) (.shrBorrow α (τ.expandSymb s b)) :=
            .shrBorrow rfl rfl hc
          obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.2.1
          simp only [Value.expandSymb, Value.toBC]
          exact ⟨⟨hchild.symm.trans (hw.1.trans hcomp), hnew,
            (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩, hcomp⟩
  | resLoan res ℓ α₀ α tp v vis β₀ β tf ts =>
      have hbc := hw.toBC
      obtain ⟨hc, hcp, hpf, hwp, hwf, hts⟩ := hw
      have hp := (metadata_compat s b tp hwp).symm
      have hf := (metadata_compat s b tf hwf).symm
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hc
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat hD ⟨hwf, hts⟩ s b
      have hnew : (Value.resLoan res ℓ α₀ α (tp.expandSymb s b) (v.expandSymb s b)
          vis β₀ β (tf.expandSymb s b) (ts.map (BC.Value.expandSymb s b))).WeakWellFormed D Δ :=
        ⟨hcurrent, hchild.symm.trans (hcp.trans hp), hp.symm.trans (hpf.trans hf),
          (BC.Compat.wellFormed_iff hD hp).mp hwp, hfuture⟩
      simp only [Value.expandSymb]
      refine ⟨hnew, BC.Compat.ofShape hbc hnew.toBC ?_⟩
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hcomp.toShape
          | true => simpa only [Value.toBC, BC.Value.shape] using hcomp.toShape
      | true => simpa only [Value.toBC, BC.Value.shape] using hchild.toShape
  | resBorrow res ℓ α₀ α tp ts β₀ β tf =>
      have hbc := hw.toBC
      obtain ⟨hpf, hwp, hwf, hts⟩ := hw
      have hp := (metadata_compat s b tp hwp).symm
      have hf := (metadata_compat s b tf hwf).symm
      obtain ⟨hcurrent, hcomp⟩ := futures_weak_compat hD ⟨hwp, hts⟩ s b
      have hnew : (Value.resBorrow res ℓ α₀ α (tp.expandSymb s b)
          (ts.map (BC.Value.expandSymb s b)) β₀ β (tf.expandSymb s b)).WeakWellFormed D Δ :=
        ⟨hp.symm.trans (hpf.trans hf), hcurrent.1,
          (BC.Compat.wellFormed_iff hD hf).mp hwf, hcurrent.2⟩
      simp only [Value.expandSymb]
      refine ⟨hnew, BC.Compat.ofShape hbc hnew.toBC ?_⟩
      cases res with
      | false =>
          simp only [Value.toBC, BC.Value.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.toShape hcomp.toShape
      | true =>
          simp only [Value.toBC, BC.Value.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.toShape hcomp.toShape
  | activatedResLoan α tp tc β tf v =>
      have hbc := hw.toBC
      have hsrc := hw.1
      simp only [BC.Value.WellFormed] at hsrc
      have hp := (metadata_compat s b tp hsrc.2.2.1).symm
      have hc := (metadata_compat s b tc hsrc.2.2.2.1).symm
      have hf := (metadata_compat s b tf hsrc.2.2.2.2).symm
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hw.2.1
      have hnewBC : (BC.Value.resLoan α (tp.expandSymb s b) (tc.expandSymb s b)
          β (tf.expandSymb s b)).WellFormed D Δ.toBC := by
        simp only [BC.Value.WellFormed]
        exact ⟨hp.symm.trans (hsrc.1.trans hc), hp.symm.trans (hsrc.2.1.trans hf),
          (BC.Compat.wellFormed_iff hD hp).mp hsrc.2.2.1,
          (BC.Compat.wellFormed_iff hD hc).mp hsrc.2.2.2.1,
          (BC.Compat.wellFormed_iff hD hf).mp hsrc.2.2.2.2⟩
      have hnew : (Value.activatedResLoan α (tp.expandSymb s b) (tc.expandSymb s b)
          β (tf.expandSymb s b) (v.expandSymb s b)).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent, hchild.symm.trans (hw.2.2.trans (repr_loan_compat hf))⟩
      simp only [Value.expandSymb]
      refine ⟨hnew, BC.Compat.ofShape hbc hnew.toBC ?_⟩
      simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  | activatedResBorrow α tp β tf v =>
      have hbc := hw.toBC
      have hsrc := hw.1
      simp only [BC.Value.WellFormed] at hsrc
      have hp := (metadata_compat s b tp hsrc.2.1).symm
      have hf := (metadata_compat s b tf hsrc.2.2).symm
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hw.2.1
      have hnewBC : (BC.Value.resBorrow α (tp.expandSymb s b)
          β (tf.expandSymb s b)).WellFormed D Δ.toBC := by
        simp only [BC.Value.WellFormed]
        exact ⟨hp.symm.trans (hsrc.1.trans hf),
          (BC.Compat.wellFormed_iff hD hp).mp hsrc.2.1,
          (BC.Compat.wellFormed_iff hD hf).mp hsrc.2.2⟩
      have hnew : (Value.activatedResBorrow α (tp.expandSymb s b)
          β (tf.expandSymb s b) (v.expandSymb s b)).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent, hchild.symm.trans (hw.2.2.trans (.mutBorrow rfl rfl hf hp))⟩
      simp only [Value.expandSymb]
      refine ⟨hnew, BC.Compat.ofShape hbc hnew.toBC ?_⟩
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hf.toShape hp.toShape
  | cyclicResLoan vis ℓ β₀ β tf ts v =>
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hw.1
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat hD hw.2 s b
      simp only [Value.expandSymb]
      refine ⟨⟨hcurrent, hfuture⟩, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using
          repr_loan_compat (α := some β) (β := some β) hcomp
  | cyclicResBorrow ℓ β₀ β tf tp ts =>
      have hf := (metadata_compat s b tf hw.2.1).symm
      have hp := (metadata_compat s b tp hw.2.2.1).symm
      obtain ⟨hcurrent, hcomp⟩ := futures_weak_compat hD hw.2.2 s b
      simp only [Value.expandSymb, Value.toBC]
      exact ⟨⟨hf.symm.trans (hw.1.trans hp),
        (BC.Compat.wellFormed_iff hD hf).mp hw.2.1, hcurrent⟩, .mutBorrow rfl rfl hf hcomp⟩
  | adt T n cons αs ts vs =>
      obtain ⟨hnew, hcomp⟩ := values_weak_compat hD s b vs hw.2.1
      simp only [Value.expandSymb]
      cases cons with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply adt_weak_compat hD hw (List.length_map ..).symm ?_ hnew hcomp
          intro i hi
          simp only [List.getElem_map]
          exact (metadata_compat s b _ (hw.2.2 _ (List.getElem_mem hi))).symm
      | true =>
          simp only [↓reduceIte]
          exact adt_weak_compat hD hw rfl (fun _ _ => .refl rfl) hnew hcomp
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.expandSymb]
          exact ⟨hw, .refl rfl⟩
      | some v =>
          obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.2.1
          simp only [Value.expandSymb, Value.toBC]
          exact ⟨⟨hchild.symm.trans hw.1, hnew, hw.2.2⟩, .refl rfl⟩
  | ifThenElse symbol bit v τ =>
      obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.1
      have hc := (metadata_compat s b τ hw.2.1).symm
      have hview : BC.Compat D (Value.ifThenElse symbol bit v τ).toBC v.toBC := by
        cases bit with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
            exact .ifThenElse rfl hw.2.2.symm (.refl rfl)
        | true =>
            simp only [Value.toBC, ↓reduceIte]
            exact .ifThenElse rfl (.refl rfl) hw.2.2.symm
      simp only [Value.expandSymb]
      split
      · exact ⟨hnew, hview.trans hchild⟩
      · have hnewView : (Value.ifThenElse symbol bit (v.expandSymb s b)
            (τ.expandSymb s b)).WeakWellFormed D Δ :=
          ⟨hnew, (BC.Compat.wellFormed_iff hD hc).mp hw.2.1,
            hchild.symm.trans (hw.2.2.trans hc)⟩
        have hout : BC.Compat D (Value.ifThenElse symbol bit (v.expandSymb s b)
            (τ.expandSymb s b)).toBC (v.expandSymb s b).toBC := by
          cases bit with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
              exact .ifThenElse rfl hnewView.2.2.symm (.refl rfl)
          | true =>
              simp only [Value.toBC, ↓reduceIte]
              exact .ifThenElse rfl (.refl rfl) hnewView.2.2.symm
        exact ⟨hnewView, hview.trans (hchild.trans hout.symm)⟩
termination_by sizeOf v

theorem values_weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (b : Bool) (vs : List Value) (hw : Values.WeakWellFormed D Δ vs) :
    Values.WeakWellFormed D Δ (vs.map (Value.expandSymb s b)) ∧
      List.Forall₂ (BC.Compat D) (vs.map Value.toBC)
        ((vs.map (Value.expandSymb s b)).map Value.toBC) := by
  cases vs with
  | nil => exact ⟨trivial, .nil⟩
  | cons v vs =>
      obtain ⟨hnew, hc⟩ := weak_compat hD s b v hw.1
      obtain ⟨hnews, hcs⟩ := values_weak_compat hD s b vs hw.2
      exact ⟨⟨hnew, hnews⟩, .cons hc hcs⟩
termination_by sizeOf vs

end

/- A physical path contracts only at a matching conditional in its source tree.
   This is a path computation, not an additional state invariant. -/
def selected (s : SymbolId) : Value → Bool
  | .ifThenElse symbol _ _ _ => s == symbol
  | _ => false

def contract (s : SymbolId) (v : Value) : PathElems → PathElems
  | [] => []
  | e :: P =>
      match v.childAt e with
      | none => e :: P
      | some child =>
          if selected s v then contract s child P else e :: contract s child P

private theorem selected_inv {s : SymbolId} {v : Value} (hs : selected s v = true) :
    ∃ bit child τ, v = .ifThenElse s bit child τ := by
  cases v with
  | ifThenElse symbol bit child τ =>
      simp only [selected, beq_iff_eq] at hs
      subst symbol
      exact ⟨bit, child, τ, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | box | adt | bot | symbolic => cases hs

private theorem child_expand {s : SymbolId} {b : Bool} {v : Value}
    (hs : selected s v = false) (e : PathElem) :
    (v.expandSymb s b).childAt e = (v.childAt e).map (Value.expandSymb s b) := by
  cases v with
  | ifThenElse symbol bit child τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.expandSymb, hne, Value.childAt]
  | deadMutBorrow α tp tc ov | deadShrBorrow α tp ov | bot ov tp =>
      cases ov with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.expandSymb, Value.childAt]
      | some child =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.expandSymb, Value.childAt]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | symbolic =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.expandSymb, Value.childAt, List.getElem?_map]

private theorem child_size {v child : Value} {e : PathElem}
    (hc : v.childAt e = some child) : sizeOf child < sizeOf v := by
  have hr : Read v [e] child := Read.cons_iff.mpr ⟨child, hc, .base rfl rfl⟩
  cases hr with
  | base he => cases he
  | var hv he hr | derefBox hv he hr | derefMutBorrow hv he hr
  | deadMutBorrow hv he hr | cyclicMutBorrow hv he hr | deadShrBorrow hv he hr
  | virtualMutLoan hv he hr | fakeMutLoan hv he hr | bot hv he hr | shrLoan hv he hr
  | activatedResBorrow hv he hr | resLoan hv he hr | activatedResLoan hv he hr
  | cyclicResLoan hv he hr | ifThenElse hv he hr =>
      subst hv
      have hnil := List.cons.inj he
      have ho := hr.det (.base hnil.2.symm rfl)
      subst child
      simp +arith
  | fieldTuple hv hi he hr | fieldAdt hv hi he hr =>
      subst hv
      have hnil := List.cons.inj he
      have ho := hr.det (.base hnil.2.symm rfl)
      subst child
      have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? hi)
      simp
      omega

private theorem selected_child {s : SymbolId} {v child : Value} {e : PathElem}
    (hs : selected s v = true) (hc : v.childAt e = some child) :
    ∃ bit τ, v = .ifThenElse s bit child τ ∧ e = .ifThenElse := by
  obtain ⟨bit, inner, τ, rfl⟩ := selected_inv hs
  cases e with
  | ifThenElse =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst child
      exact ⟨bit, τ, rfl, rfl⟩
  | deref | loan | bot | var | cycle | field => simp [Value.childAt] at hc

/-- Forward physical reads use the source-driven contracted path; arbitrary
    read nodes may coincide after contraction, and no injectivity is asserted. -/
theorem read_forward {v out : Value} {P : PathElems} (s : SymbolId) (b : Bool)
    (hr : Read v P out) :
    Read (v.expandSymb s b) (contract s v P) (out.expandSymb s b) := by
  induction P generalizing v with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst out
      exact .base rfl rfl
  | cons e P ih =>
      obtain ⟨child, hc, hchildRead⟩ := Read.cons_iff.mp hr
      cases hs : selected s v with
      | false =>
          simp only [contract, hc, hs, Bool.false_eq_true, ↓reduceIte]
          apply Read.cons_iff.mpr
          refine ⟨child.expandSymb s b, ?_, ih hchildRead⟩
          rw [child_expand hs, hc]
          rfl
      | true =>
          obtain ⟨bit, τ, rfl, rfl⟩ := selected_child hs hc
          simpa only [Value.expandSymb, contract, Value.childAt, selected,
            beq_self_eq_true, ↓reduceIte] using ih hchildRead

/-- Every target read comes from a source node whose own wrapper is retained.
    Deleted conditional roots are skipped rather than mistaken for endpoints. -/
theorem read_back {v out : Value} {Q : PathElems} (s : SymbolId) (b : Bool)
    (hr : Read (v.expandSymb s b) Q out) :
    ∃ P source, Read v P source ∧ contract s v P = Q ∧
      out = source.expandSymb s b ∧ selected s source = false := by
  cases hs : selected s v with
  | true =>
      obtain ⟨bit, child, τ, rfl⟩ := selected_inv hs
      simp only [Value.expandSymb, ↓reduceIte] at hr
      obtain ⟨P, source, hread, hP, hout, hsel⟩ := read_back s b hr
      refine ⟨.ifThenElse :: P, source, .ifThenElse rfl rfl hread, ?_, hout, hsel⟩
      simpa only [contract, selected, Value.childAt, beq_self_eq_true, ↓reduceIte] using hP
  | false =>
      cases Q with
      | nil =>
          exact ⟨[], v, .base rfl rfl, rfl, hr.det (.base rfl rfl), hs⟩
      | cons e Q =>
          obtain ⟨child', hc', hr⟩ := Read.cons_iff.mp hr
          rw [child_expand hs] at hc'
          obtain ⟨child, hc, he⟩ := Option.map_eq_some_iff.mp hc'
          subst child'
          obtain ⟨P, source, hread, hP, hout, hsel⟩ := read_back s b hr
          refine ⟨e :: P, source, Read.cons_iff.mpr ⟨child, hc, hread⟩, ?_, hout, hsel⟩
          simp only [contract, hc, hs, Bool.false_eq_true, ↓reduceIte, hP]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    first
    | exact child_size hc
    | subst_vars; simp +arith

/-- Appending a physical suffix commutes with contraction after reading its
    source prefix, so retained owner edges can be transported structurally. -/
theorem contract_append {v out : Value} {P : PathElems} (s : SymbolId)
    (hr : Read v P out) (Q : PathElems) :
    contract s v (P ++ Q) = contract s v P ++ contract s out Q := by
  induction P generalizing v with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst out
      rfl
  | cons e P ih =>
      obtain ⟨child, hc, hr⟩ := Read.cons_iff.mp hr
      simp only [List.cons_append, contract, hc]
      cases hs : selected s v with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, ih hr]
      | true => simp only [↓reduceIte, ih hr]

private theorem endpoint_not_selected {s : SymbolId} {v : Value}
    (h : v.loanId ≠ none ∨ v.mutBorrowId ≠ none) : selected s v = false := by
  cases hs : selected s v with
  | false => rfl
  | true =>
      obtain ⟨bit, child, τ, rfl⟩ := selected_inv hs
      simp [Value.loanId, Value.mutBorrowId] at h

theorem heads {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ)
    (s : SymbolId) (b : Bool) (hs : selected s v = false) :
    WeakHeads.loan v = WeakHeads.loan (v.expandSymb s b) ∧
      WeakHeads.borrow v = WeakHeads.borrow (v.expandSymb s b) := by
  cases v with
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ α τ ts =>
      simp only [Value.expandSymb, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.1).toShape]
      trivial
  | mutBorrow ℓ α₀ α τ v =>
      simp only [Value.expandSymb, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.2).toShape]
      trivial
  | cyclicMutBorrow ℓ α tp tc v =>
      have hc := (weak_compat hD s b v hw.2.2.1).2.toShape
      simp only [Value.expandSymb, WeakHeads.loan, WeakHeads.borrow, ← hc]
      trivial
  | resBorrow res ℓ α₀ α τ ts β₀ β tf =>
      simp only [Value.expandSymb, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.1).toShape]
      trivial
  | cyclicResBorrow ℓ β₀ β tf τ ts =>
      simp only [Value.expandSymb, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.2.1).toShape]
      trivial
  | resLoan res ℓ α₀ α tp v vis β₀ β τ ts =>
      simp only [Value.expandSymb, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.2.2.2.1).toShape]
      trivial
  | cyclicResLoan vis ℓ β₀ β τ ts v =>
      simp only [Value.expandSymb, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.1).toShape]
      trivial
  | ifThenElse symbol bit child τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      simp [Value.expandSymb, hne, WeakHeads.loan, WeakHeads.borrow]
  | deadMutBorrow α tp tc ov | deadShrBorrow α tp ov | bot ov tp =>
      cases ov with
      | none | some => simp [Value.expandSymb, WeakHeads.loan, WeakHeads.borrow]
  | lit | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | activatedResBorrow | activatedResLoan | box | adt | symbolic =>
      simp [Value.expandSymb, WeakHeads.loan, WeakHeads.borrow]

theorem bindings_expand (s : SymbolId) (b : Bool) (Ω : Env) :
    (Ω.expandSymb s b).bindings =
      Ω.bindings.map (fun p => (p.1, p.2.expandSymb s b)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e elems ih =>
          cases e with
          | frame =>
              simpa only [Env.expandSymb, Env.bindings, List.map_cons,
                List.filterMap_cons_none] using ih
          | binding binder v =>
              simpa only [Env.expandSymb, Env.bindings, List.map_cons,
                List.filterMap_cons, List.cons.injEq, true_and] using ih

theorem lookup_expand (s : SymbolId) (b : Bool) (Ω : Env) (i : Nat) :
    (Ω.expandSymb s b).lookup i = (Ω.lookup i).map (Value.expandSymb s b) := by
  simp only [Env.lookup, bindings_expand, List.getElem?_map, Option.map_map]
  rfl

def envContract (s : SymbolId) (Ω : Env) (π : Path) : Path :=
  ⟨π.pos, match Ω.lookup π.pos with
    | some v => contract s v π.projs
    | none => π.projs⟩

theorem envRead_forward {Ω : Env} {π : Path} {v : Value}
    (s : SymbolId) (b : Bool) (hr : EnvRead Ω π v) :
    EnvRead (Ω.expandSymb s b) (envContract s Ω π) (v.expandSymb s b) := by
  cases hr with
  | base hl hr =>
      rename_i root
      refine .base (v₀ := root.expandSymb s b) ?_ ?_
      · simp only [envContract, lookup_expand, hl, Option.map_some]
      · simpa only [envContract, hl] using read_forward s b hr

theorem envRead_back {Ω : Env} {ρ : Path} {w : Value}
    (s : SymbolId) (b : Bool) (hr : EnvRead (Ω.expandSymb s b) ρ w) :
    ∃ π v, EnvRead Ω π v ∧ envContract s Ω π = ρ ∧
      w = v.expandSymb s b ∧ selected s v = false := by
  cases hr with
  | base hl hr =>
      rw [lookup_expand] at hl
      obtain ⟨root, hroot, he⟩ := Option.map_eq_some_iff.mp hl
      subst he
      obtain ⟨P, v, hread, hP, hw, hs⟩ := read_back s b hr
      refine ⟨⟨ρ.pos, P⟩, v, .base hroot hread, ?_, hw, hs⟩
      simp only [envContract, hroot, hP]

theorem env_weakWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Ω.WeakWellFormed D Δ Γ) (s : SymbolId) (b : Bool) :
    (Ω.expandSymb s b).WeakWellFormed D Δ Γ := by
  have hbindings : ∀ p ∈ (Ω.expandSymb s b).bindings, p.2.WeakWellFormed D Δ := by
    intro p hp
    rw [bindings_expand] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (weak_compat hw.declsWf s b q.2 (hw.bindingsWf q hq)).1
  apply hw.relocate_heads hbindings (fun π ρ => envContract s Ω π = ρ)
  · intro π v hr hv
    exact ⟨envContract s Ω π, v.expandSymb s b, envRead_forward s b hr, rfl,
      heads hw.declsWf (hw.read hr) s b (endpoint_not_selected hv)⟩
  · intro ρ w hr hendpoint
    obtain ⟨π, v, hread, he, rfl, hs⟩ := envRead_back s b hr
    exact ⟨π, v, hread, he, heads hw.declsWf (hw.read hread) s b hs⟩
  · intro π ρ ρ' v v' he he' hr hr' hv hv'
    exact he'.symm.trans he

private theorem cyclicMutLoan_source {s : SymbolId} {b : Bool} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {tf : BC.Value} {ts : List BC.Value}
    (hs : selected s v = false)
    (he : v.expandSymb s b = .cyclicMutLoan vis ℓ α tf ts) :
    ∃ tf₀ ts₀, v = .cyclicMutLoan vis ℓ α tf₀ ts₀ := by
  cases v with
  | cyclicMutLoan vis₀ ℓ₀ α₀ tf₀ ts₀ =>
      simp only [Value.expandSymb, Value.cyclicMutLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, htf, hts⟩ := he
      exact ⟨tf₀, ts₀, rfl⟩
  | ifThenElse symbol bit child τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      simp [Value.expandSymb, hne] at he
  | deadMutBorrow α tp tc ov | deadShrBorrow α tp ov | bot ov tp =>
      cases ov with
      | none | some => simp [Value.expandSymb] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | symbolic =>
      simp [Value.expandSymb] at he

private theorem cyclicResBorrow_source {s : SymbolId} {b : Bool} {v : Value}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {tf tp : BC.Value}
    {ts : List BC.Value} (hs : selected s v = false)
    (he : v.expandSymb s b = .cyclicResBorrow ℓ β₀ β tf tp ts) :
    ∃ tf₀ tp₀ ts₀, v = .cyclicResBorrow ℓ β₀ β tf₀ tp₀ ts₀ := by
  cases v with
  | cyclicResBorrow ℓ₁ β₁ β' tf₀ tp₀ ts₀ =>
      simp only [Value.expandSymb, Value.cyclicResBorrow.injEq] at he
      obtain ⟨rfl, rfl, rfl, htf, htp, hts⟩ := he
      exact ⟨tf₀, tp₀, ts₀, rfl⟩
  | ifThenElse symbol bit child τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      simp [Value.expandSymb, hne] at he
  | deadMutBorrow α tp tc ov | deadShrBorrow α tp ov | bot ov tp =>
      cases ov with
      | none | some => simp [Value.expandSymb] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | symbolic =>
      simp [Value.expandSymb] at he

private theorem contract_cons_prefix {s : SymbolId} {v : Value}
    (hs : selected s v = false) (e : PathElem) (Q : PathElems) :
    [e] <+: contract s v (e :: Q) := by
  cases hc : v.childAt e with
  | none =>
      simp only [contract, hc]
      exact ⟨Q, rfl⟩
  | some child =>
      simp only [contract, hc, hs, Bool.false_eq_true, ↓reduceIte]
      exact ⟨contract s child Q, rfl⟩

/-- A cyclic owner's first physical edge is retained; contractions strictly
    below it preserve the reviewed containment prefix. -/
theorem owner_prefix {Ω : Env} {π ρ : Path} {v : Value} {e : PathElem}
    (s : SymbolId) (hr : EnvRead Ω π v) (hs : selected s v = false)
    (hp : (π ++ [e]).IsPrefix ρ) :
    (envContract s Ω π ++ [e]).IsPrefix (envContract s Ω ρ) := by
  cases hr with
  | base hl hread =>
      have hroot : Ω.lookup ρ.pos = some _ := hp.1 ▸ hl
      obtain ⟨Q, hQ⟩ := PathElems.isPrefix_exists_append hp.2
      refine ⟨hp.1, ?_⟩
      change ((envContract s Ω π).projs ++ [e]) <+: (envContract s Ω ρ).projs
      simp only [envContract, hl, hroot]
      rw [hQ]
      change _ <+: contract s _ ((π.projs ++ [e]) ++ Q)
      rw [List.append_assoc, contract_append s hread]
      obtain ⟨suffix, he⟩ := contract_cons_prefix hs e Q
      refine ⟨suffix, ?_⟩
      rw [List.append_assoc, he]
      rfl

/-- Conditional contraction preserves both original cyclic-owner containment
    clauses; it neither drops endpoints nor changes reserved initial lifetimes. -/
theorem env_closedCycles {Ω : Env} (hclosed : Ω.ClosedCycles) (s : SymbolId) (b : Bool) :
    (Ω.expandSymb s b).ClosedCycles := by
  constructor
  · intro ρ vis ℓ α tf ts hr
    obtain ⟨π, v, hread, hπ, he, hs⟩ := envRead_back s b hr
    obtain ⟨tf₀, ts₀, rfl⟩ := cyclicMutLoan_source hs he.symm
    obtain ⟨π_b, β, tp, tc, child, hb, hprefix⟩ := hclosed.1 hread
    refine ⟨envContract s Ω π_b, β, tp.expandSymb s b, tc.expandSymb s b,
      child.expandSymb s b, ?_, ?_⟩
    · simpa only [Value.expandSymb] using envRead_forward s b hb
    · rw [← hπ]
      exact owner_prefix s hb rfl hprefix
  · intro ρ ℓ β₀ β tf tp ts hr
    obtain ⟨π, v, hread, hπ, he, hs⟩ := envRead_back s b hr
    obtain ⟨tf₀, tp₀, ts₀, rfl⟩ := cyclicResBorrow_source hs he.symm
    obtain ⟨π_l, vis, β_l, tf_l, ts_l, child, hl, hprefix⟩ := hclosed.2 hread
    refine ⟨envContract s Ω π_l, vis, β_l, tf_l.expandSymb s b,
      ts_l.map (BC.Value.expandSymb s b), child.expandSymb s b, ?_, ?_⟩
    · simpa only [Value.expandSymb] using envRead_forward s b hl
    · rw [← hπ]
      exact owner_prefix s hl rfl hprefix

end BorrowCheck.LLBCA.SymbolicExpansion
