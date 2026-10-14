module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Representation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Relocation
import all BorrowCheck.LLBCA.Proofs.RawRepresentation

@[expose] public section

namespace BorrowCheck.LLBCA.SymbolicExpansion

open private repr_futures repr_loan_compat repr_shrLoan_compat repr_bot_compat repr_adt_fold
  from BorrowCheck.LLBCA.Proofs.RawRepresentation

/-- Selecting compatible Boolean views preserves the uninstantiated layout.
    Constructor layout arguments and bottom annotations are not traversed. -/
theorem metadata_compat {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (symbol : BC.SymbolId) (b : Bool) (v : BC.Value)
    (hw : v.WellFormedRec D δ) :
    BC.Compat D (v.expand symbol b) v := by
  revert hw
  apply BC.Value.rec
    (motive_1 := fun v => v.WellFormedRec D δ →
      BC.Compat D (v.expand symbol b) v)
    (motive_2 := fun vs => ∀ i (hi : i < vs.length),
      vs[i].WellFormedRec D δ → BC.Compat D (vs[i].expand symbol b) vs[i])
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [BC.Value.expand]
    exact .refl rfl
  case tuple =>
    intro vs ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    refine .tuple rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw _ (List.getElem_mem (by simpa using hi)))
  case mutBorrow =>
    intro α p c ihp ihc hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  case shrBorrow =>
    intro α v ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact .shrBorrow rfl rfl (ih hw)
  case mutLoan =>
    intro α v ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact (BC.Compat.mutLoan rfl (ih hw)).trans
      (BC.Compat.mutLoan rfl (.refl rfl)).symm
  case shrLoan =>
    intro α v ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact (BC.Compat.shrLoan rfl (ih hw)).trans
      (BC.Compat.shrLoan rfl (.refl rfl)).symm
  case resBorrow =>
    intro α p β f ihp ihf hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact (BC.Compat.resBorrow rfl
      (.mutBorrow rfl rfl (ihf hw.2.2) (ihp hw.2.1))).trans
      (BC.Compat.resBorrow rfl (.refl rfl)).symm
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    have hp := ihp hw.2.2.1
    have hc := ihc hw.2.2.2.1
    have hf := ihf hw.2.2.2.2
    exact (BC.Compat.resLoan rfl
      (hp.trans (hw.1.trans hc.symm))
      (hc.trans (hw.1.symm.trans (hw.2.1.trans hf.symm))) hc).trans
      (BC.Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) (.refl rfl)).symm
  case box =>
    intro v ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    exact .box rfl rfl (ih hw)
  case adt =>
    intro T αs vs ih hw
    simp only [BC.Value.WellFormedRec] at hw
    simp only [BC.Value.expand]
    refine .adt rfl rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw.2 _ (List.getElem_mem (by simpa using hi)))
  case cons =>
    intro T n ts vs iht ihv hw
    simp only [BC.Value.expand]
    obtain ⟨hargs, ⟨T_d, hd, hτ, hn, hf, hfields⟩, hwfields⟩ :=
      BC.Value.WellFormedRec.cons_iff.mp hw
    have hold : BC.Compat D (.cons T n ts vs)
        (.adt T (List.replicate T_d.lifetimes.length none) ts) := by
      refine .consAdt rfl rfl hd (by simp) rfl (fun j hj => .refl rfl) hn rfl hf.symm ?_
      intro j hj
      exact (hfields j (by omega) hj).symm
    have hnew : BC.Compat D (.cons T n ts (vs.map (BC.Value.expand symbol b)))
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
  case fnPtr =>
    intro n C τs τ ihs ih hw
    rw [BC.Value.WellFormedRec.fnPtr_iff] at hw
    simp only [BC.Value.expand]
    refine .fnPtr rfl rfl (List.length_map ..) ?_ (ih hw.2)
    intro i hi
    simpa only [List.getElem_map] using
      ihs i (by simpa using hi) (hw.1 _ (List.getElem_mem (by simpa using hi)))
  case ifThenElse =>
    intro s left right ihl ihr hw
    simp only [BC.Value.WellFormedRec] at hw
    have hl := ihl hw.2.1
    have hr := ihr hw.2.2
    by_cases hs : symbol = s
    · subst s
      cases b with
      | false =>
          simp only [BC.Value.expand, ↓reduceIte, Bool.false_eq_true]
          exact hr.trans (BC.Compat.ifThenElse rfl hw.1 (.refl rfl)).symm
      | true =>
          simp only [BC.Value.expand, ↓reduceIte]
          exact hl.trans (BC.Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm
    · simp only [BC.Value.expand, hs, ↓reduceIte]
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
    (hD : D.WellFormed) (hw : τ.WellFormedRec D Δ.toBC)
    (h : BC.Compat D (τ.subst Δ.layoutSubst) w) (s : SymbolId) (b : Bool) :
    BC.Compat D ((τ.expand s b).subst Δ.layoutSubst) w := by
  have hc := metadata_compat s b τ hw
  exact (Call.compat_subst hD hw.arityOk hc.symm).symm.trans h

/-- Runtime expansion retains the actual payload, independently of its stored
    conditional bit, and therefore retains the exact raw LLBC representation. -/
theorem toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ) (h : ToLLBC D Δ v w)
    (s : SymbolId) (b : Bool) : ToLLBC D Δ (v.expand s b) w := by
  induction h with
  | lit hv he =>
      subst hv
      simpa only [Value.expand] using ToLLBC.lit rfl he
  | var hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨τ, hlookup, hτ, hcompat, hchild⟩ := hw
      simpa only [Value.expand] using ToLLBC.var rfl (ih hchild)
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
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .mutLoan rfl (metadata_layout hD hw.1 hc s b) he
  | mutBorrow hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .mutBorrow rfl (ih hw.2.1) he
  | deadMutBorrow hv hc he =>
      subst hv
      rename_i α τ_p_0 τ_p τ_c_0 τ_c τ
      simp only [Value.WeakWellFormed] at hw
      have htype : (BC.Value.mutBorrow α τ_p τ_c).WellFormedRec D Δ.toBC := by
        simp only [BC.Value.WellFormedRec]
        exact ⟨hw.1, hw.2.1, hw.2.2.1⟩
      have hcompat := metadata_layout hD htype hc s b
      simp only [BC.Value.expand] at hcompat
      simp only [Value.expand]
      exact .deadMutBorrow rfl hcompat he
  | cyclicMutLoan hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .cyclicMutLoan rfl (metadata_layout hD hw.1 hc s b) he
  | cyclicMutBorrow hv ht hc he ih =>
      subst hv
      rename_i v_c w w_c ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c τ
      simp only [Value.WeakWellFormed] at hw
      have htype : (BC.Value.mutBorrow α τ_p τ_c).WellFormedRec D Δ.toBC := by
        simp only [BC.Value.WellFormedRec]
        exact ⟨hw.1, hw.2.2.2.1, hw.2.2.2.2.1⟩
      have hcompat := metadata_layout hD htype ht s b
      simp only [BC.Value.expand] at hcompat
      simp only [Value.expand]
      exact .cyclicMutBorrow rfl hcompat (ih hw.2.2.1) he
  | virtualMutLoan hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .virtualMutLoan rfl (ih hw.1)
  | fakeMutLoan hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .fakeMutLoan rfl (ih hw)
  | shrLoan hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .shrLoan rfl (ih hw) he
  | shrBorrow hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .shrBorrow rfl (metadata_layout hD hw.2.2 hc s b) he
  | deadShrBorrow hv hc he =>
      subst hv
      rename_i α τ₀ τ τ'
      simp only [Value.WeakWellFormed] at hw
      have htype : (BC.Value.shrBorrow α τ).WellFormedRec D Δ.toBC := by
        simp only [BC.Value.WellFormedRec]
        exact hw.1
      have hcompat := metadata_layout hD htype hc s b
      simp only [BC.Value.expand] at hcompat
      simp only [Value.expand]
      exact .deadShrBorrow rfl hcompat he
  | resBorrow hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .resBorrow rfl (metadata_layout hD hw.2.1 hc s b) he
  | activatedResBorrow hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .activatedResBorrow rfl (ih hw.2.1)
  | cyclicResBorrow hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .cyclicResBorrow rfl (metadata_layout hD hw.2.2.2.2.1 hc s b) he
  | resLoan hv hc ht he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .resLoan rfl (ih hw.1) (metadata_layout hD hw.2.2.2.2.1 ht s b) he
  | activatedResLoan hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .activatedResLoan rfl (ih hw.2.1)
  | cyclicResLoan hv hc ht he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .cyclicResLoan rfl (ih hw.1) (metadata_layout hD hw.2.1 ht s b) he
  | box hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .box rfl (ih hw) he
  | adt hv htypes hvalues ht hc he ih =>
      subst hv
      rename_i T n cons αs ts ts' vs ws
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      have hchildren : ∀ k (hk : k < (vs.map (Value.expand s b)).length),
          ToLLBC D Δ (vs.map (Value.expand s b))[k]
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
      simpa only [Value.expand] using ToLLBC.botNone rfl hc he
  | botSome hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      exact .botSome rfl (ih hw.2.1)
  | ifThenElse hv hc ih =>
      subst hv
      rename_i symbol bit payload τ
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expand]
      split
      · exact ih hw.1
      · exact .ifThenElse rfl (ih hw.1)
  | fnPtr hv hτs hw' =>
      subst hv
      simp only [Value.expand]
      exact .fnPtr rfl hτs hw'

/-- Expansion changes neither frames nor binders and retains every converted
    binding's exact LLBC value. -/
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
    (hw : τ.WellFormedRec D Δ.toBC ∧
      ∀ t ∈ ts, t.WellFormedRec D Δ.toBC ∧ BC.Compat D τ t) (s : SymbolId) (b : Bool) :
    ((τ.expand s b).WellFormedRec D Δ.toBC ∧
      ∀ t ∈ ts.map (BC.Value.expand s b),
        t.WellFormedRec D Δ.toBC ∧ BC.Compat D (τ.expand s b) t) ∧
    BC.Compat D (latestFuture τ ts)
      (latestFuture (τ.expand s b) (ts.map (BC.Value.expand s b))) := by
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
  have hheaderSrc : BC.Value.WellFormedRec D Δ.toBC
      (.adt T (αs.getD (List.replicate Td.lifetimes.length none)) ts) :=
    BC.Value.WellFormedRec.adt_iff.mpr ⟨⟨Td, hd, ((length_coe _).trans hchoose).symm, ht.symm⟩, hargsWf⟩
  have hheaderWf := (BC.Compat.wellFormedRec_iff hD hheader).mp hheaderSrc
  have hshapes : ts.map BC.Value.shape = ts'.map BC.Value.shape := by
    have hs := hheader.toShape
    simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using hs
  have hnew : (Value.adt T n cons αs ts' ws).WeakWellFormed D Δ := by
    refine ⟨⟨Td, hd, hshape, hα, hlen.symm.trans ht, hn, ?_⟩, hchildren,
      (BC.Value.WellFormedRec.adt_iff.mp hheaderWf).2⟩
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
    have hfield := BC.TypeDecl.fieldTypes_compatRec hD hd hheaderSrc hheaderWf hshapes i hif' hif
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
    (v.expand s b).WeakWellFormed D Δ ∧
      BC.Compat D v.toBC (v.expand s b).toBC := by
  cases v with
  | lit tag lv =>
      simp only [Value.expand]
      exact ⟨hw, .refl rfl⟩
  | fnPtr f τs τ_fn τ_fn_0 =>
      obtain ⟨hwτs, hwτ, f_d, hf, ⟨n, κs, hcs⟩, hlτ, hc₀, hw₀⟩ := hw
      have hc := metadata_compat s b τ_fn hwτ
      have hc0 := metadata_compat s b τ_fn_0 hw₀
      simp only [Value.expand, Value.toBC]
      exact ⟨⟨hwτs, (BC.Compat.wellFormedRec_iff hD hc).mpr hwτ, f_d, hf,
        ⟨n, κs, hcs.trans hc.symm⟩, hlτ, hc0.trans (hc₀.trans hc.symm),
        (BC.Compat.wellFormedRec_iff hD hc0).mpr hw₀⟩, hc.symm⟩
  | var a v =>
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hv
      simp only [Value.expand, Value.toBC]
      exact ⟨⟨τ, hl, ht, hcomp.symm.trans hc, hnew⟩, .refl rfl⟩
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
      obtain ⟨hnew, hcomp⟩ := futures_weak_compat hD hw s b
      simp only [Value.expand]
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using
          repr_loan_compat hcomp
  | cyclicMutLoan vis ℓ Α_c α tf ts =>
      obtain ⟨hnew, hcomp⟩ := futures_weak_compat hD hw s b
      simp only [Value.expand]
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_loan_compat hcomp
  | mutBorrow ℓ α₀ α tp₀ tp v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw.2.1
      have hp := (metadata_compat s b tp hw.2.2.1).symm
      have hp₀ := (metadata_compat s b tp₀ hw.2.2.2.2).symm
      simp only [Value.expand, Value.toBC]
      exact ⟨⟨hcomp.symm.trans (hw.1.trans hp), hnew,
        (BC.Compat.wellFormedRec_iff hD hp).mp hw.2.2.1, hp.symm.trans (hw.2.2.2.1.trans hp₀),
        (BC.Compat.wellFormedRec_iff hD hp₀).mp hw.2.2.2.2⟩, .mutBorrow rfl rfl hp hcomp⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      obtain ⟨hpc, hwp, hwc, hpp₀, hwp₀, hc₀c, hwc₀⟩ := hw
      have hp := (metadata_compat s b tp hwp).symm
      have hc := (metadata_compat s b tc hwc).symm
      have hp₀ := (metadata_compat s b τ_p_0 hwp₀).symm
      have hc₀ := (metadata_compat s b τ_c_0 hwc₀).symm
      simp only [Value.expand, Value.toBC]
      exact ⟨⟨hp.symm.trans (hpc.trans hc),
        (BC.Compat.wellFormedRec_iff hD hp).mp hwp,
        (BC.Compat.wellFormedRec_iff hD hc).mp hwc,
        hp.symm.trans (hpp₀.trans hp₀), (BC.Compat.wellFormedRec_iff hD hp₀).mp hwp₀,
        hc₀.symm.trans (hc₀c.trans hc), (BC.Compat.wellFormedRec_iff hD hc₀).mp hwc₀⟩,
        .mutBorrow rfl rfl hp hc⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      obtain ⟨hpc, hvc, hwv, hwp, hwc, hpp₀, hwp₀, hc₀c, hwc₀⟩ := hw
      have hp := (metadata_compat s b tp hwp).symm
      have hc := (metadata_compat s b tc hwc).symm
      have hp₀ := (metadata_compat s b τ_p_0 hwp₀).symm
      have hc₀ := (metadata_compat s b τ_c_0 hwc₀).symm
      obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hwv
      simp only [Value.expand, Value.toBC]
      exact ⟨⟨hp.symm.trans (hpc.trans hc), hchild.symm.trans (hvc.trans hc),
        hnew, (BC.Compat.wellFormedRec_iff hD hp).mp hwp,
        (BC.Compat.wellFormedRec_iff hD hc).mp hwc,
        hp.symm.trans (hpp₀.trans hp₀), (BC.Compat.wellFormedRec_iff hD hp₀).mp hwp₀,
        hc₀.symm.trans (hc₀c.trans hc), (BC.Compat.wellFormedRec_iff hD hc₀).mp hwc₀⟩,
        .mutBorrow rfl rfl hp hc⟩
  | virtualMutLoan α₀ α v tf ts =>
      obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.1
      have hc := (metadata_compat s b tf hw.2.2.1).symm
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat hD hw.2.2 s b
      simp only [Value.expand, Value.toBC]
      exact ⟨⟨hnew, hchild.symm.trans (hw.2.1.trans hc), hfuture⟩,
        repr_loan_compat hcomp⟩
  | fakeMutLoan α v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw
      simp only [Value.expand, Value.toBC]
      exact ⟨hnew, repr_loan_compat hcomp⟩
  | shrLoan vis ℓ α v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw
      simp only [Value.expand]
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_shrLoan_compat hcomp
  | shrBorrow ℓ α₀ τ₀ α τ =>
      have h₀ := (metadata_compat s b τ₀ hw.2.1).symm
      have hc := (metadata_compat s b τ hw.2.2).symm
      simp only [Value.expand, Value.toBC]
      exact ⟨⟨h₀.symm.trans (hw.1.trans hc),
        (BC.Compat.wellFormedRec_iff hD h₀).mp hw.2.1,
        (BC.Compat.wellFormedRec_iff hD hc).mp hw.2.2⟩, .shrBorrow rfl rfl hc⟩
  | deadShrBorrow α τ₀ τ =>
      obtain ⟨hwτ, h₀c, hw₀⟩ := hw
      have hc := (metadata_compat s b τ hwτ).symm
      have h₀ := (metadata_compat s b τ₀ hw₀).symm
      simp only [Value.expand, Value.toBC]
      exact ⟨⟨(BC.Compat.wellFormedRec_iff hD hc).mp hwτ, h₀.symm.trans (h₀c.trans hc),
        (BC.Compat.wellFormedRec_iff hD h₀).mp hw₀⟩, .shrBorrow rfl rfl hc⟩
  | resLoan res ℓ α₀ α tp v vis β₀ β tf ts =>
      have hbc := hw.toBC
      obtain ⟨hc, hcp, hpf, hwp, hwf, hts⟩ := hw
      have hp := (metadata_compat s b tp hwp).symm
      have hf := (metadata_compat s b tf hwf).symm
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hc
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat hD ⟨hwf, hts⟩ s b
      have hnew : (Value.resLoan res ℓ α₀ α (tp.expand s b) (v.expand s b)
          vis β₀ β (tf.expand s b) (ts.map (BC.Value.expand s b))).WeakWellFormed D Δ :=
        ⟨hcurrent, hchild.symm.trans (hcp.trans hp), hp.symm.trans (hpf.trans hf),
          (BC.Compat.wellFormedRec_iff hD hp).mp hwp, hfuture⟩
      simp only [Value.expand]
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC ?_⟩
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hcomp.toShape
          | true => simpa only [Value.toBC, BC.Value.shape] using hcomp.toShape
      | true => simpa only [Value.toBC, BC.Value.shape] using hchild.toShape
  | resBorrow res ℓ α₀ α tp ts β₀ β tf₀ tf =>
      have hbc := hw.toBC
      obtain ⟨hpf, hwp, hwf, hfpin, hwfpin, hts⟩ := hw
      have hp := (metadata_compat s b tp hwp).symm
      have hf := (metadata_compat s b tf hwf).symm
      have hf₀ := (metadata_compat s b tf₀ hwfpin).symm
      obtain ⟨hcurrent, hcomp⟩ := futures_weak_compat hD ⟨hwp, hts⟩ s b
      have hnew : (Value.resBorrow res ℓ α₀ α (tp.expand s b)
          (ts.map (BC.Value.expand s b)) β₀ β (tf₀.expand s b) (tf.expand s b)).WeakWellFormed
          D Δ :=
        ⟨hp.symm.trans (hpf.trans hf), hcurrent.1,
          (BC.Compat.wellFormedRec_iff hD hf).mp hwf, hf.symm.trans (hfpin.trans hf₀),
          (BC.Compat.wellFormedRec_iff hD hf₀).mp hwfpin, hcurrent.2⟩
      simp only [Value.expand]
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC ?_⟩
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
      simp only [BC.Value.WellFormedRec] at hsrc
      have hp := (metadata_compat s b tp hsrc.2.2.1).symm
      have hc := (metadata_compat s b tc hsrc.2.2.2.1).symm
      have hf := (metadata_compat s b tf hsrc.2.2.2.2).symm
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hw.2.1
      have hnewBC : (BC.Value.resLoan α (tp.expand s b) (tc.expand s b)
          β (tf.expand s b)).WellFormedRec D Δ.toBC := by
        simp only [BC.Value.WellFormedRec]
        exact ⟨hp.symm.trans (hsrc.1.trans hc), hp.symm.trans (hsrc.2.1.trans hf),
          (BC.Compat.wellFormedRec_iff hD hp).mp hsrc.2.2.1,
          (BC.Compat.wellFormedRec_iff hD hc).mp hsrc.2.2.2.1,
          (BC.Compat.wellFormedRec_iff hD hf).mp hsrc.2.2.2.2⟩
      have hnew : (Value.activatedResLoan α (tp.expand s b) (tc.expand s b)
          β (tf.expand s b) (v.expand s b)).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent, hchild.symm.trans (hw.2.2.trans (repr_loan_compat hf))⟩
      simp only [Value.expand]
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC ?_⟩
      simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  | activatedResBorrow α tp β tf v =>
      have hbc := hw.toBC
      have hsrc := hw.1
      simp only [BC.Value.WellFormedRec] at hsrc
      have hp := (metadata_compat s b tp hsrc.2.1).symm
      have hf := (metadata_compat s b tf hsrc.2.2).symm
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hw.2.1
      have hnewBC : (BC.Value.resBorrow α (tp.expand s b)
          β (tf.expand s b)).WellFormedRec D Δ.toBC := by
        simp only [BC.Value.WellFormedRec]
        exact ⟨hp.symm.trans (hsrc.1.trans hf),
          (BC.Compat.wellFormedRec_iff hD hp).mp hsrc.2.1,
          (BC.Compat.wellFormedRec_iff hD hf).mp hsrc.2.2⟩
      have hnew : (Value.activatedResBorrow α (tp.expand s b)
          β (tf.expand s b) (v.expand s b)).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent, hchild.symm.trans (hw.2.2.trans (.mutBorrow rfl rfl hf hp))⟩
      simp only [Value.expand]
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC ?_⟩
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hf.toShape hp.toShape
  | cyclicResLoan vis ℓ Α_c β₀ β tf ts v =>
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hw.1
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat hD hw.2 s b
      simp only [Value.expand]
      refine ⟨⟨hcurrent, hfuture⟩, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using
          repr_loan_compat hcomp
  | cyclicResBorrow ℓ Α_c β₀ β tf₀ tf tp ts =>
      have hf := (metadata_compat s b tf hw.2.1).symm
      have hf₀ := (metadata_compat s b tf₀ hw.2.2.2.1).symm
      have hp := (metadata_compat s b tp hw.2.2.2.2.1).symm
      obtain ⟨hcurrent, hcomp⟩ := futures_weak_compat hD hw.2.2.2.2 s b
      simp only [Value.expand, Value.toBC]
      exact ⟨⟨hf.symm.trans (hw.1.trans hp),
        (BC.Compat.wellFormedRec_iff hD hf).mp hw.2.1, hf.symm.trans (hw.2.2.1.trans hf₀),
        (BC.Compat.wellFormedRec_iff hD hf₀).mp hw.2.2.2.1, hcurrent⟩,
        .mutBorrow rfl rfl hf hcomp⟩
  | adt T n cons αs ts vs =>
      obtain ⟨hnew, hcomp⟩ := values_weak_compat hD s b vs hw.2.1
      simp only [Value.expand]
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
          simp only [Value.expand]
          exact ⟨hw, .refl rfl⟩
      | some v =>
          obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.2.1
          simp only [Value.expand, Value.toBC]
          exact ⟨⟨hchild.symm.trans hw.1, hnew, hw.2.2⟩, .refl rfl⟩
  | ifThenElse symbol bit v τ_i_0 τ =>
      obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.1
      have hc := (metadata_compat s b τ hw.2.1).symm
      have hi := (metadata_compat s b τ_i_0 hw.2.2.2.2).symm
      have hview : BC.Compat D (Value.ifThenElse symbol bit v τ_i_0 τ).toBC v.toBC := by
        cases bit with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
            exact .ifThenElse rfl hw.2.2.1.symm (.refl rfl)
        | true =>
            simp only [Value.toBC, ↓reduceIte]
            exact .ifThenElse rfl (.refl rfl) hw.2.2.1.symm
      simp only [Value.expand]
      split
      · exact ⟨hnew, hview.trans hchild⟩
      · have hnewView : (Value.ifThenElse symbol bit (v.expand s b)
            (τ_i_0.expand s b) (τ.expand s b)).WeakWellFormed D Δ :=
          ⟨hnew, (BC.Compat.wellFormedRec_iff hD hc).mp hw.2.1,
            hchild.symm.trans (hw.2.2.1.trans hc),
            hi.symm.trans (hw.2.2.2.1.trans hc), (BC.Compat.wellFormedRec_iff hD hi).mp hw.2.2.2.2⟩
        have hout : BC.Compat D (Value.ifThenElse symbol bit (v.expand s b)
            (τ_i_0.expand s b) (τ.expand s b)).toBC (v.expand s b).toBC := by
          cases bit with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
              exact .ifThenElse rfl hnewView.2.2.1.symm (.refl rfl)
          | true =>
              simp only [Value.toBC, ↓reduceIte]
              exact .ifThenElse rfl (.refl rfl) hnewView.2.2.1.symm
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

/- A physical path contracts only at a matching conditional in its source tree.
   This is a path computation, not an additional state invariant. -/
def selected (s : SymbolId) : Value → Bool
  | .ifThenElse symbol _ _ _ _ => s == symbol
  | _ => false

def contract (s : SymbolId) (v : Value) : PathElems → PathElems
  | [] => []
  | e :: P =>
      match v.childAt e with
      | none => e :: P
      | some child =>
          if selected s v then contract s child P else e :: contract s child P

private theorem selected_inv {s : SymbolId} {v : Value} (hs : selected s v = true) :
    ∃ bit child τ_i_0 τ, v = .ifThenElse s bit child τ_i_0 τ := by
  cases v with
  | ifThenElse symbol bit child τ_i_0 τ =>
      simp only [selected, beq_iff_eq] at hs
      subst symbol
      exact ⟨bit, child, τ_i_0, τ, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | box | adt | bot | fnPtr => cases hs

private theorem child_expand {s : SymbolId} {b : Bool} {v : Value}
    (hs : selected s v = false) (e : PathElem) :
    (v.expand s b).childAt e = (v.childAt e).map (Value.expand s b) := by
  cases v with
  | ifThenElse symbol bit child τ_i_0 τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.expand, hne, Value.childAt]
  | deadMutBorrow α tp₀ tp tc₀ tc | deadShrBorrow α tp₀ tp =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.expand, Value.childAt]
  | bot ov tp =>
      cases ov with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.expand, Value.childAt]
      | some v =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.expand, Value.childAt]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.expand, Value.childAt, List.getElem?_map]

private theorem child_size {v child : Value} {e : PathElem}
    (hc : v.childAt e = some child) : sizeOf child < sizeOf v := by
  have hr : Read v [e] child := Read.cons_iff.mpr ⟨child, hc, .base rfl rfl⟩
  cases hr with
  | base he => cases he
  | var hv he hr | derefBox hv he hr | derefMutBorrow hv he hr
  | cyclicMutBorrow hv he hr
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
    ∃ bit τ_i_0 τ, v = .ifThenElse s bit child τ_i_0 τ ∧ e = .ifThenElse := by
  obtain ⟨bit, inner, τ_i_0, τ, rfl⟩ := selected_inv hs
  cases e with
  | ifThenElse =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst child
      exact ⟨bit, τ_i_0, τ, rfl, rfl⟩
  | deref | loan | bot | var | cycle | field => simp [Value.childAt] at hc

/-- Forward physical reads use the source-driven contracted path; arbitrary
    read nodes may coincide after contraction, and no injectivity is asserted. -/
theorem read_forward {v out : Value} {P : PathElems} (s : SymbolId) (b : Bool)
    (hr : Read v P out) :
    Read (v.expand s b) (contract s v P) (out.expand s b) := by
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
          refine ⟨child.expand s b, ?_, ih hchildRead⟩
          rw [child_expand hs, hc]
          rfl
      | true =>
          obtain ⟨bit, τ_i_0, τ, rfl, rfl⟩ := selected_child hs hc
          simpa only [Value.expand, contract, Value.childAt, selected,
            beq_self_eq_true, ↓reduceIte] using ih hchildRead

/-- Every target read comes from a source node whose own wrapper is retained.
    Deleted conditional roots are skipped rather than mistaken for endpoints. -/
theorem read_back {v out : Value} {Q : PathElems} (s : SymbolId) (b : Bool)
    (hr : Read (v.expand s b) Q out) :
    ∃ P source, Read v P source ∧ contract s v P = Q ∧
      out = source.expand s b ∧ selected s source = false := by
  cases hs : selected s v with
  | true =>
      obtain ⟨bit, child, τ_i_0, τ, rfl⟩ := selected_inv hs
      simp only [Value.expand, ↓reduceIte] at hr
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
      obtain ⟨bit, child, τ_i_0, τ, rfl⟩ := selected_inv hs
      simp [Value.loanId, Value.mutBorrowId] at h

theorem heads {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ)
    (s : SymbolId) (b : Bool) (hs : selected s v = false) :
    WeakHeads.loan v = WeakHeads.loan (v.expand s b) ∧
      WeakHeads.borrow v = WeakHeads.borrow (v.expand s b) := by
  cases v with
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.1).toShape]
      trivial
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.2.1).toShape]
      trivial
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      have hc := (weak_compat hD s b v hw.2.2.1).2.toShape
      simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow, ← hc]
      trivial
  | resBorrow res ℓ α₀ α τ ts β₀ β tf₀ tf =>
      simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.1).toShape]
      trivial
  | cyclicResBorrow ℓ Α_c β₀ β tf₀ tf τ ts =>
      simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.2.2.2.1).toShape]
      trivial
  | resLoan res ℓ α₀ α tp v vis β₀ β τ ts =>
      simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.2.2.2.1).toShape]
      trivial
  | cyclicResLoan vis ℓ Α_c β₀ β τ ts v =>
      simp only [Value.expand, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.1).toShape]
      trivial
  | ifThenElse symbol bit child τ_i_0 τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      simp [Value.expand, hne, WeakHeads.loan, WeakHeads.borrow]
  | deadMutBorrow | deadShrBorrow =>
      simp [Value.expand, WeakHeads.loan, WeakHeads.borrow]
  | bot ov tp =>
      cases ov with
      | none => simp [Value.expand, WeakHeads.loan, WeakHeads.borrow]
      | some v => simp [Value.expand, WeakHeads.loan, WeakHeads.borrow]
  | lit | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | activatedResBorrow | activatedResLoan | box | adt | fnPtr =>
      simp [Value.expand, WeakHeads.loan, WeakHeads.borrow]

theorem bindings_expand (s : SymbolId) (b : Bool) (Ω : Env) :
    (Ω.expand s b).bindings =
      Ω.bindings.map (fun p => (p.1, p.2.expand s b)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e elems ih =>
          cases e with
          | frame =>
              simpa only [Env.expand, Env.bindings, List.map_cons,
                List.filterMap_cons_none] using ih
          | binding binder v =>
              simpa only [Env.expand, Env.bindings, List.map_cons,
                List.filterMap_cons, List.cons.injEq, true_and] using ih

theorem lookup_expand (s : SymbolId) (b : Bool) (Ω : Env) (i : Nat) :
    (Ω.expand s b).lookup i = (Ω.lookup i).map (Value.expand s b) := by
  simp only [Env.lookup, bindings_expand, List.getElem?_map, Option.map_map]
  rfl

def envContract (s : SymbolId) (Ω : Env) (π : Path) : Path :=
  ⟨π.pos, match Ω.lookup π.pos with
    | some v => contract s v π.projs
    | none => π.projs⟩

theorem envRead_forward {Ω : Env} {π : Path} {v : Value}
    (s : SymbolId) (b : Bool) (hr : EnvRead Ω π v) :
    EnvRead (Ω.expand s b) (envContract s Ω π) (v.expand s b) := by
  cases hr with
  | base hl hr =>
      rename_i root
      refine .base (v₀ := root.expand s b) ?_ ?_
      · simp only [envContract, lookup_expand, hl, Option.map_some]
      · simpa only [envContract, hl] using read_forward s b hr

theorem envRead_back {Ω : Env} {ρ : Path} {w : Value}
    (s : SymbolId) (b : Bool) (hr : EnvRead (Ω.expand s b) ρ w) :
    ∃ π v, EnvRead Ω π v ∧ envContract s Ω π = ρ ∧
      w = v.expand s b ∧ selected s v = false := by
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
    (Ω.expand s b).WeakWellFormed D Δ Γ := by
  have hbindings : ∀ p ∈ (Ω.expand s b).bindings, p.2.WeakWellFormed D Δ := by
    intro p hp
    rw [bindings_expand] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (weak_compat hw.declsWf s b q.2 (hw.bindingsWf q hq)).1
  apply hw.relocate_heads hbindings (fun π ρ => envContract s Ω π = ρ)
  · intro π v hr hv
    exact ⟨envContract s Ω π, v.expand s b, envRead_forward s b hr, rfl,
      heads hw.declsWf (hw.read hr) s b (endpoint_not_selected hv)⟩
  · intro ρ w hr hendpoint
    obtain ⟨π, v, hread, he, rfl, hs⟩ := envRead_back s b hr
    exact ⟨π, v, hread, he, heads hw.declsWf (hw.read hread) s b hs⟩
  · intro π ρ ρ' v v' he he' hr hr' hv hv'
    exact he'.symm.trans he

private theorem cyclicMutLoan_source {s : SymbolId} {b : Bool} {v : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {tf : BC.Value}
    {ts : List BC.Value} (hs : selected s v = false)
    (he : v.expand s b = .cyclicMutLoan vis ℓ Α_c α tf ts) :
    ∃ tf₀ ts₀, v = .cyclicMutLoan vis ℓ Α_c α tf₀ ts₀ := by
  cases v with
  | cyclicMutLoan vis₀ ℓ₀ Α₀ α₀ tf₀ ts₀ =>
      simp only [Value.expand, Value.cyclicMutLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, htf, hts⟩ := he
      exact ⟨tf₀, ts₀, rfl⟩
  | ifThenElse symbol bit child τ_i_0 τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      simp [Value.expand, hne] at he
  | deadMutBorrow | deadShrBorrow =>
      simp [Value.expand] at he
  | bot ov tp =>
      cases ov with
      | none => simp [Value.expand] at he
      | some v => simp [Value.expand] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr =>
      simp [Value.expand] at he

private theorem cyclicResBorrow_source {s : SymbolId} {b : Bool} {v : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {g tf tp : BC.Value}
    {ts : List BC.Value} (hs : selected s v = false)
    (he : v.expand s b = .cyclicResBorrow ℓ Α_c β₀ β g tf tp ts) :
    ∃ g₀ tf₀ tp₀ ts₀, v = .cyclicResBorrow ℓ Α_c β₀ β g₀ tf₀ tp₀ ts₀ := by
  cases v with
  | cyclicResBorrow ℓ₁ Α₁ β₁ β' g₀ tf₀ tp₀ ts₀ =>
      simp only [Value.expand, Value.cyclicResBorrow.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, hg, htf, htp, hts⟩ := he
      exact ⟨g₀, tf₀, tp₀, ts₀, rfl⟩
  | ifThenElse symbol bit child τ_i_0 τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      simp [Value.expand, hne] at he
  | deadMutBorrow | deadShrBorrow =>
      simp [Value.expand] at he
  | bot ov tp =>
      cases ov with
      | none => simp [Value.expand] at he
      | some v => simp [Value.expand] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr =>
      simp [Value.expand] at he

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
    (Ω.expand s b).ClosedCycles := by
  constructor
  · intro ρ vis ℓ A α tf ts hr
    obtain ⟨π, v, hread, hπ, he, hs⟩ := envRead_back s b hr
    obtain ⟨tf₀, ts₀, rfl⟩ := cyclicMutLoan_source hs he.symm
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, child, hb, hprefix⟩ := hclosed.1 hread
    refine ⟨envContract s Ω π_b, β, tp₀.expand s b, tp.expand s b, tc₀.expand s b,
      tc.expand s b, child.expand s b, ?_, ?_⟩
    · simpa only [Value.expand] using envRead_forward s b hb
    · rw [← hπ]
      exact owner_prefix s hb rfl hprefix
  · intro ρ ℓ A β₀ β g tf tp ts hr
    obtain ⟨π, v, hread, hπ, he, hs⟩ := envRead_back s b hr
    obtain ⟨g₀, tf₀, tp₀, ts₀, rfl⟩ := cyclicResBorrow_source hs he.symm
    obtain ⟨π_l, vis, β_l, tf_l, ts_l, child, hl, hprefix⟩ := hclosed.2 hread
    refine ⟨envContract s Ω π_l, vis, β_l, tf_l.expand s b,
      ts_l.map (BC.Value.expand s b), child.expand s b, ?_, ?_⟩
    · simpa only [Value.expand] using envRead_forward s b hl
    · rw [← hπ]
      exact owner_prefix s hl rfl hprefix

end BorrowCheck.LLBCA.SymbolicExpansion
