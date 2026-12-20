module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Representation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Relocation
public import BorrowCheck.LLBCA.Proofs.ExpandTyping
import all BorrowCheck.LLBCA.Proofs.RawRepresentation

@[expose] public section

namespace BorrowCheck.LLBCA.SymbolicExpansion

open private repr_futures repr_loan_compat repr_shrLoan_compat repr_bot_compat repr_adt_fold
  from BorrowCheck.LLBCA.Proofs.RawRepresentation

/-- Selecting compatible Boolean views preserves the uninstantiated layout.
    Constructor layout arguments and bottom annotations are not traversed. -/
theorem metadata_compat {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (symbol : BC.SymbolicId) (b : Bool) (v : BC.Ty)
    (hw : v.WellFormedV D δ) :
    BC.Compat D (v.expandFn symbol b) v :=
  BC.Ty.compat_expandRec symbol b v hw.toL hw.toLCv

/-- Instantiate the compatible layouts, rather than commuting instantiation
    with expansion (which need not commute on type-variable images). -/
theorem metadata_layout {D : BC.DeclCtx} {Δ : TyVarCtx} {τ w : BC.Ty}
    (hD : D.WellFormed) (hw : τ.WellFormedV D Δ.toBC)
    (h : BC.Compat D (τ.subst Δ.layoutSubst) w) (s : SymbolicId) (b : Bool)
    (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D ((τ.expandFn s b).subst Δ.layoutSubst) w := by
  have hc := metadata_compat s b τ hw
  exact (Call.compat_layout hD hw.toL.arityOk hc.symm).symm.trans h

/-- Runtime expansion retains the actual payload, independently of its stored
    conditional bit, and therefore retains the exact raw LLBC representation. -/
theorem toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ) (h : ToLLBC D Δ v w)
    (s : SymbolicId) (b : Bool)
    (hΔc : Δ.TypesClosed := by types_closed) : ToLLBC D Δ (v.expandFn s b) w := by
  induction h with
  | lit hv he =>
      subst hv
      simpa only [Value.expandFn] using ToLLBC.lit rfl he
  | var hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨τ, hlookup, hτ, hcompat, hchild⟩ := hw
      simpa only [Value.expandFn] using ToLLBC.var rfl (ih hchild)
  | tuple hv he hlen hchildren ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      refine .tuple rfl he ((List.length_map ..).trans hlen) ?_
      intro i hi
      simp only [List.getElem_map]
      exact ih i (by simpa using hi) (hw.mem (List.getElem_mem (by simpa using hi)))
  | mutLoan hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .mutLoan rfl (metadata_layout hD hw.1.toV hc s b) he
  | mutBorrow hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .mutBorrow rfl (ih hw.2.1) he
  | pinnedMutBorrow hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .pinnedMutBorrow rfl (ih hw.2.2.1) he
  | deadMutBorrowSome hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .deadMutBorrowSome rfl (ih hw.2.2.2.2.2.2.2.2)
  | deadMutBorrowNone hv hc he =>
      subst hv
      rename_i α τ_p_0 τ_p τ_c_0 τ_c τ
      simp only [Value.WeakWellFormed] at hw
      have htype : (BC.Ty.mutBorrow α τ_p τ_c).WellFormedV D Δ.toBC :=
        BC.Ty.WellFormedV.mutBorrow_iff.mpr ⟨hw.1, hw.2.1.toV, hw.2.2.1.toV, by simp⟩
      have hcompat := metadata_layout hD htype hc s b
      simp only [BC.Ty.expandFn] at hcompat
      simp only [Value.expandFn]
      exact .deadMutBorrowNone rfl hcompat he
  | cyclicMutLoan hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .cyclicMutLoan rfl (metadata_layout hD hw.1.toV hc s b) he
  | cyclicMutBorrow hv ht hc he ih =>
      subst hv
      rename_i v_c w w_c ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c τ
      simp only [Value.WeakWellFormed] at hw
      have htype : (BC.Ty.mutBorrow α τ_p τ_c).WellFormedV D Δ.toBC :=
        BC.Ty.WellFormedV.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.2.1.toV, hw.2.2.2.2.1.toV, by simp⟩
      have hcompat := metadata_layout hD htype ht s b
      simp only [BC.Ty.expandFn] at hcompat
      simp only [Value.expandFn]
      exact .cyclicMutBorrow rfl hcompat (ih hw.2.2.1) he
  | virtualMutLoan hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .virtualMutLoan rfl (ih hw.1)
  | fakeMutLoan hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .fakeMutLoan rfl (ih hw)
  | shrLoan hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .shrLoan rfl (ih hw) he
  | shrBorrow hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .shrBorrow rfl (metadata_layout hD hw.2.2.toV hc s b) he
  | deadShrBorrowSome hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .deadShrBorrowSome rfl (ih hw.2.2.2.2)
  | deadShrBorrowNone hv hc he =>
      subst hv
      rename_i α τ₀ τ τ'
      simp only [Value.WeakWellFormed] at hw
      have htype : (BC.Ty.shrBorrow α τ).WellFormedV D Δ.toBC :=
        BC.Ty.WellFormedV.shrBorrow_iff.mpr ⟨hw.1.toV, by simp⟩
      have hcompat := metadata_layout hD htype hc s b
      simp only [BC.Ty.expandFn] at hcompat
      simp only [Value.expandFn]
      exact .deadShrBorrowNone rfl hcompat he
  | resBorrow hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .resBorrow rfl (metadata_layout hD hw.2.1.toV hc s b) he
  | activatedResBorrow hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .activatedResBorrow rfl (ih hw.2.1)
  | cyclicResBorrow hv hc he =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .cyclicResBorrow rfl (metadata_layout hD hw.2.2.2.2.1.toV hc s b) he
  | resLoan hv hc ht he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .resLoan rfl (ih hw.1) (metadata_layout hD hw.2.2.2.2.1.toV ht s b) he
  | activatedResLoan hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .activatedResLoan rfl (ih hw.2.1)
  | cyclicResLoan hv hc ht he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .cyclicResLoan rfl (ih hw.1) (metadata_layout hD hw.2.1.toV ht s b) he
  | box hv hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .box rfl (ih hw) he
  | adt hv htypes hvalues ht hc he ih =>
      subst hv
      rename_i T n cons αs ts ts' vs ws ηs ζ φ
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      have hchildren : ∀ k (hk : k < (vs.map (Value.expandFn s b)).length),
          ToLLBC D Δ (vs.map (Value.expandFn s b))[k]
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
          exact metadata_layout hD (((hw.2.2 _ (List.getElem_mem (by simpa using hj))))).toV
            (ht j (by simpa using hj)) s b
      | true =>
          simp only [↓reduceIte]
          exact .adt rfl htypes ((List.length_map ..).trans hvalues) ht hchildren he
  | variants hv htypes hvalues ht hc he ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      refine .variants rfl htypes ((List.length_map ..).trans hvalues) ht ?_ he
      intro k hk
      simp only [List.getElem_map]
      exact ih k (by simpa using hk) (hw.2.2.mem (List.getElem_mem (by simpa using hk)))
  | botNone hv hc he =>
      subst hv
      simpa only [Value.expandFn] using ToLLBC.botNone rfl hc he
  | botSome hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      exact .botSome rfl (ih hw.2.1)
  | ifThenElse hv hc ih =>
      subst hv
      rename_i symbol bit payload τ
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.expandFn]
      split
      · exact ih hw.1
      · exact .ifThenElse rfl (ih hw.1)
  | fnPtr hv hτs hw' =>
      subst hv
      simp only [Value.expandFn]
      exact .fnPtr rfl hτs hw'

/-- Expansion changes neither frames nor binders and retains every converted
    binding's exact LLBC value. -/
theorem envToLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {Ω_l : LLBC.Env}
    (hD : D.WellFormed) (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (h : EnvToLLBC D Δ Ω Ω_l) (s : SymbolicId) (b : Bool)
    (hΔc : Δ.TypesClosed := by types_closed) :
    EnvToLLBC D Δ (Ω.expandFn s b) Ω_l := by
  induction h with
  | empty he hl =>
      subst he
      exact .empty rfl hl
  | frame he hl h ih =>
      subst he
      apply EnvToLLBC.frame (Ω'_r := Env.expandFn s b _) rfl hl
      apply ih
      intro p hp
      exact hw p hp
  | binding he hl hv h ih =>
      subst he
      rename_i binder v w
      apply EnvToLLBC.binding (Ω'_r := Env.expandFn s b _) rfl hl
      · apply toLLBC hD ?_ hv s b
        exact hw (binder, v) (by simp [Env.bindings])
      · apply ih
        intro p hp
        exact hw p (by simpa [Env.bindings] using Or.inr hp)

private theorem futures_weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ : BC.Ty} {ts : List BC.Ty} (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ.toBC ∧
      ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t) (s : SymbolicId) (b : Bool) :
    ((τ.expandFn s b).WellFormed D Δ.toBC ∧
      ∀ t ∈ ts.map (BC.Ty.expandFn s b),
        t.WellFormed D Δ.toBC ∧ BC.Compat D (τ.expandFn s b) t) ∧
    BC.Compat D (latestFuture τ ts)
      (latestFuture (τ.expandFn s b) (ts.map (BC.Ty.expandFn s b))) := by
  refine repr_futures hD (metadata_compat s b τ hw.1.toV).symm ?_ hw
  intro t ht
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  exact (metadata_compat s b τ hw.1.toV).trans
    ((hw.2 t₀ ht₀).2.trans (metadata_compat s b t₀ ((hw.2 t₀ ht₀).1).toV).symm)

private theorem adt_weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {cons : Bool} {αs αs' : Option LLBCA.AdtHeader}
    {ts ts' : List BC.Ty} {vs ws : List Value}
    (hD : D.WellFormed) (hw : (Value.adt T n cons αs ts vs ηs ζ φ).WeakWellFormed D Δ)
    (hsame : αs'.map Prod.fst = αs.map Prod.fst)
    (hhdr : ∀ Td, D.HasTypeDecl T Td → ∀ as θ₀, αs' = some (as, θ₀) →
      (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
        θ₀ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
        αs₀.length = Td.lifetimes.length ∧ τs₀.length = Td.typeVars.length) ∧
      BC.Ty.WellFormed D Δ.toBC θ₀ ∧ BC.Compat D θ₀ (.adt T (as.map BC.LftVar.ofOpt) ts'))
    (hlen : ts.length = ts'.length)
    (hargs : ∀ i (hi : i < ts.length), BC.Compat D ts[i] ts'[i])
    (hchildren : Values.WeakWellFormed D Δ ws)
    (hcomp : List.Forall₂ (BC.Compat D) (vs.map Value.toBC) (ws.map Value.toBC))
    (hargsW' : ∀ τ ∈ ts', τ.WellFormed D Δ.toBC) :
    (Value.adt T n cons αs' ts' ws ηs ζ φ).WeakWellFormed D Δ ∧
      BC.Compat D (Value.adt T n cons αs ts vs ηs ζ φ).toBC
        (Value.adt T n cons αs' ts' ws ηs ζ φ).toBC := by
  obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hcons, hf⟩, hvs, hargsWf⟩ := hw
  have hchoose : ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).length =
      Td.lifetimes.length := by
    cases αs with
    | none => simp
    | some αs => exact (hα αs.1 αs.2 rfl).1
  have hheader : BC.Compat D
      (.adt T ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts)
      (.adt T ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts') :=
    .adt (αs := (αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none))
      (αs' := (αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none))
      (by rw [coeLft_eq_map]) (by rw [coeLft_eq_map]) rfl hlen hargs
  have hheaderSrc : BC.Ty.WellFormedL D Δ.toBC
      (.adt T ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts) :=
    BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨Td, hd, ((length_coe _).trans hchoose).symm, ht.symm⟩, (fun _x _hx => (hargsWf _x _hx).toL)⟩
  have hheaderC : (BC.Ty.adt T ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts).Closed := by
    refine ⟨fun α hα => ?_, BC.Tys.LC_iff.mpr fun τ hτ => (hargsWf τ hτ).closed⟩
    rw [coeLft_eq_map] at hα
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
    exact BC.LftVar.LC_ofOpt [] a
  have hheaderWf := (BC.Compat.wellFormedL_iff hD hheader hheaderC).mp hheaderSrc
  have hshapes : ts.map BC.Ty.shape = ts'.map BC.Ty.shape := by
    have hs := hheader.toShape
    simpa only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] using hs
  have hshape' : cons = true ↔ αs' = none := by
    rw [← Option.map_eq_none_iff (f := Prod.fst), hsame, Option.map_eq_none_iff]
    exact hshape
  have hα' : ∀ as θ₀, αs' = some (as, θ₀) → as.length = Td.lifetimes.length ∧
      (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
        θ₀ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
        αs₀.length = Td.lifetimes.length ∧ τs₀.length = Td.typeVars.length) ∧
      BC.Ty.WellFormed D Δ.toBC θ₀ ∧ BC.Compat D θ₀ (.adt T (as.map BC.LftVar.ofOpt) ts') := by
    intro as θ₀ he
    have h₁ : αs.map Prod.fst = some as := by rw [← hsame, he]; rfl
    obtain ⟨⟨as', θ'⟩, hαs, has⟩ := Option.map_eq_some_iff.mp h₁
    subst has
    exact ⟨(hα as' θ' hαs).1, hhdr Td hd as' θ₀ he⟩
  have hnew : (Value.adt T n cons αs' ts' ws ηs ζ φ).WeakWellFormed D Δ := by
    refine ⟨⟨Td, hd, hshape', hα', hlen.symm.trans ht, hn, hcons, ?_⟩, hchildren, hargsW'⟩
    dsimp only
    rw [hsame]
    intro fields he
    subst fields
    obtain ⟨hlenf, hf⟩ := hf _ rfl
    have hlenf' :
        (Td.fieldTypes n ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts).length =
        (Td.fieldTypes n ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts').length := by
      simp [BC.TypeDecl.fieldTypes]
    have hlenv : vs.length = ws.length := by simpa using hcomp.length_eq
    refine ⟨by omega, ?_⟩
    intro i hi hif
    have hiv : i < vs.length := by omega
    have hif' : i < (Td.fieldTypes n
        ((αs.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts).length := by omega
    have hfield := BC.TypeDecl.fieldTypes_compatRec hD hd
      (by rw [← coeLft_eq_map]; exact hheaderSrc) (by rw [← coeLft_eq_map]; exact hheaderWf)
      hshapes (fun τ hτ => (hargsWf τ hτ).closed) (fun τ hτ => (hargsW' τ hτ).closed) i hif' hif
    have hchild := hcomp.get (by simpa using hiv) (by simpa using hi)
    simp only [List.get_eq_getElem, List.getElem_map] at hchild
    exact hchild.symm.trans ((hf i hiv hif').trans hfield)
  have hold : (Value.adt T n cons αs ts vs ηs ζ φ).WeakWellFormed D Δ :=
    ⟨⟨Td, hd, hshape, hα, ht, hn, hcons, hf⟩, hvs, hargsWf⟩
  refine ⟨hnew, (repr_adt_fold hd hold).trans (hheader.trans ?_)⟩
  rw [← hsame]
  exact (repr_adt_fold hd hnew).symm

mutual

/-- Expansion preserves the original weak local checks and the canonical BC
    view's compatibility, even where a variable or bottom annotation is kept. -/
theorem weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolicId) (b : Bool) (v : Value) (hw : v.WeakWellFormed D Δ) :
    (v.expandFn s b).WeakWellFormed D Δ ∧
      BC.Compat D v.toBC (v.expandFn s b).toBC := by
  cases v with
  | lit tag lv =>
      simp only [Value.expandFn]
      exact ⟨hw, .refl⟩
  | fnPtr f τs τ_fn τ_fn_0 =>
      obtain ⟨hwτs, hwτ, f_d, hf, ⟨n, κs, hcs⟩, hlτ, hc₀, hw₀⟩ := hw
      have hc := metadata_compat s b τ_fn hwτ.toV
      have hc0 := metadata_compat s b τ_fn_0 hw₀.toV
      simp only [Value.expandFn, Value.toBC]
      exact ⟨⟨hwτs, wellFormed_expand hD s b hwτ, f_d, hf,
        ⟨n, κs, hcs.1, hcs.2.trans hc.symm⟩, hlτ, hc0.trans (hc₀.trans hc.symm),
        wellFormed_expand hD s b hw₀⟩, hc.symm⟩
  | var a v =>
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hv
      simp only [Value.expandFn, Value.toBC]
      exact ⟨⟨τ, hl, ht, hcomp.symm.trans hc, hnew⟩, .refl⟩
  | tuple vs =>
      obtain ⟨hnew, hcomp⟩ := values_weak_compat hD s b vs hw
      simp only [Value.expandFn, Value.toBC]
      refine ⟨hnew, .tuple rfl rfl hcomp.length_eq ?_⟩
      intro i hi
      exact hcomp.get hi (by simpa only [← hcomp.length_eq] using hi)
  | box v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw
      simp only [Value.expandFn, Value.toBC]
      exact ⟨hnew, .box rfl rfl hcomp⟩
  | mutLoan vis ℓ α₀ α tf ts =>
      obtain ⟨hnew, hcomp⟩ := futures_weak_compat hD hw s b
      simp only [Value.expandFn]
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true =>
          simp only [Value.toBC]
          exact repr_loan_compat (α := some α) (β := some α) hcomp
  | cyclicMutLoan vis ℓ Α_c α tf ts =>
      obtain ⟨hnew, hcomp⟩ := futures_weak_compat hD hw s b
      simp only [Value.expandFn]
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_loan_compat hcomp
  | mutBorrow ℓ α₀ α tp₀ tp v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw.2.1
      have hp := (metadata_compat s b tp hw.2.2.1.toV).symm
      have hp₀ := (metadata_compat s b tp₀ hw.2.2.2.2.toV).symm
      simp only [Value.expandFn, Value.toBC]
      exact ⟨⟨hcomp.symm.trans (hw.1.trans hp), hnew,
        wellFormed_expand hD s b hw.2.2.1, hp.symm.trans (hw.2.2.2.1.trans hp₀),
        wellFormed_expand hD s b hw.2.2.2.2⟩, .mutBorrow rfl rfl hp hcomp⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc ov =>
      cases ov with
      | none =>
          obtain ⟨hpc, hwp, hwc, hpp₀, hwp₀, hc₀c, hwc₀⟩ := hw
          have hp := (metadata_compat s b tp hwp.toV).symm
          have hc := (metadata_compat s b tc hwc.toV).symm
          have hp₀ := (metadata_compat s b τ_p_0 hwp₀.toV).symm
          have hc₀ := (metadata_compat s b τ_c_0 hwc₀.toV).symm
          simp only [Value.expandFn, Value.toBC]
          exact ⟨⟨hp.symm.trans (hpc.trans hc),
            wellFormed_expand hD s b hwp,
            wellFormed_expand hD s b hwc,
            hp.symm.trans (hpp₀.trans hp₀), wellFormed_expand hD s b hwp₀,
            hc₀.symm.trans (hc₀c.trans hc), wellFormed_expand hD s b hwc₀⟩,
            .mutBorrow rfl rfl hp hc⟩
      | some v =>
          obtain ⟨hpc, hwp, hwc, hpp₀, hwp₀, hc₀c, hwc₀, hct, hwv⟩ := hw
          have hp := (metadata_compat s b tp hwp.toV).symm
          have hc := (metadata_compat s b tc hwc.toV).symm
          have hp₀ := (metadata_compat s b τ_p_0 hwp₀.toV).symm
          have hc₀ := (metadata_compat s b τ_c_0 hwc₀.toV).symm
          have hcomp : BC.Compat D (.mutBorrow α tp tc)
              (.mutBorrow α (tp.expandFn s b) (tc.expandFn s b)) :=
            .mutBorrow rfl rfl hp hc
          obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hwv
          simp only [Value.expandFn, Value.toBC]
          exact ⟨⟨hp.symm.trans (hpc.trans hc),
            wellFormed_expand hD s b hwp,
            wellFormed_expand hD s b hwc,
            hp.symm.trans (hpp₀.trans hp₀), wellFormed_expand hD s b hwp₀,
            hc₀.symm.trans (hc₀c.trans hc), wellFormed_expand hD s b hwc₀,
            hchild.symm.trans (hct.trans hcomp), hnew⟩, hcomp⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      obtain ⟨hpc, hvc, hwv, hwp, hwc, hpp₀, hwp₀, hc₀c, hwc₀⟩ := hw
      have hp := (metadata_compat s b tp hwp.toV).symm
      have hc := (metadata_compat s b tc hwc.toV).symm
      have hp₀ := (metadata_compat s b τ_p_0 hwp₀.toV).symm
      have hc₀ := (metadata_compat s b τ_c_0 hwc₀.toV).symm
      obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hwv
      simp only [Value.expandFn, Value.toBC]
      exact ⟨⟨hp.symm.trans (hpc.trans hc), hchild.symm.trans (hvc.trans hc),
        hnew, wellFormed_expand hD s b hwp,
        wellFormed_expand hD s b hwc,
        hp.symm.trans (hpp₀.trans hp₀), wellFormed_expand hD s b hwp₀,
        hc₀.symm.trans (hc₀c.trans hc), wellFormed_expand hD s b hwc₀⟩,
        .mutBorrow rfl rfl hp hc⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 tp tc v =>
      obtain ⟨hpc, hvc, hwv, hwp, hwc, hpp₀, hwp₀⟩ := hw
      have hp := (metadata_compat s b tp hwp.toV).symm
      have hc := (metadata_compat s b tc hwc.toV).symm
      have hp₀ := (metadata_compat s b τ_p_0 hwp₀.toV).symm
      obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hwv
      simp only [Value.expandFn, Value.toBC]
      exact ⟨⟨hp.symm.trans (hpc.trans hc), hchild.symm.trans (hvc.trans hc),
        hnew, wellFormed_expand hD s b hwp, wellFormed_expand hD s b hwc,
        hp.symm.trans (hpp₀.trans hp₀), wellFormed_expand hD s b hwp₀⟩,
        .mutBorrow rfl rfl hp hc⟩
  | virtualMutLoan α₀ α v tf ts =>
      obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.1
      have hc := (metadata_compat s b tf hw.2.2.1.toV).symm
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat hD hw.2.2 s b
      simp only [Value.expandFn, Value.toBC]
      exact ⟨⟨hnew, hchild.symm.trans (hw.2.1.trans hc), hfuture⟩,
        repr_loan_compat (α := some α) (β := some α) hcomp⟩
  | fakeMutLoan α v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw
      simp only [Value.expandFn, Value.toBC]
      exact ⟨hnew, repr_loan_compat hcomp⟩
  | shrLoan vis ℓ α v =>
      obtain ⟨hnew, hcomp⟩ := weak_compat hD s b v hw
      simp only [Value.expandFn]
      refine ⟨hnew, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_shrLoan_compat hcomp
  | shrBorrow ℓ α₀ τ₀ α τ =>
      have h₀ := (metadata_compat s b τ₀ hw.2.1.toV).symm
      have hc := (metadata_compat s b τ hw.2.2.toV).symm
      simp only [Value.expandFn, Value.toBC]
      exact ⟨⟨h₀.symm.trans (hw.1.trans hc),
        wellFormed_expand hD s b hw.2.1,
        wellFormed_expand hD s b hw.2.2⟩, .shrBorrow rfl rfl hc⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          obtain ⟨hwτ, h₀c, hw₀⟩ := hw
          have hc := (metadata_compat s b τ hwτ.toV).symm
          have h₀ := (metadata_compat s b τ₀ hw₀.toV).symm
          simp only [Value.expandFn, Value.toBC]
          exact ⟨⟨wellFormed_expand hD s b hwτ, h₀.symm.trans (h₀c.trans hc),
            wellFormed_expand hD s b hw₀⟩, .shrBorrow rfl rfl hc⟩
      | some v =>
          obtain ⟨hwτ, h₀c, hw₀, hct, hwv⟩ := hw
          have hc := (metadata_compat s b τ hwτ.toV).symm
          have h₀ := (metadata_compat s b τ₀ hw₀.toV).symm
          have hcomp : BC.Compat D (.shrBorrow α τ) (.shrBorrow α (τ.expandFn s b)) :=
            .shrBorrow rfl rfl hc
          obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hwv
          simp only [Value.expandFn, Value.toBC]
          exact ⟨⟨wellFormed_expand hD s b hwτ, h₀.symm.trans (h₀c.trans hc),
            wellFormed_expand hD s b hw₀, hchild.symm.trans (hct.trans hcomp), hnew⟩, hcomp⟩
  | resLoan res ℓ α₀ α tp v vis β₀ β tf ts =>
      have hbc := hw.toBC
      have hbcl := hw.toBC_closed
      obtain ⟨hc, hcp, hpf, hwp, hwf, hts⟩ := hw
      have hp := (metadata_compat s b tp hwp.toV).symm
      have hf := (metadata_compat s b tf hwf.toV).symm
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hc
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat hD ⟨hwf, hts⟩ s b
      have hnew : (Value.resLoan res ℓ α₀ α (tp.expandFn s b) (v.expandFn s b)
          vis β₀ β (tf.expandFn s b) (ts.map (BC.Ty.expandFn s b))).WeakWellFormed D Δ :=
        ⟨hcurrent, hchild.symm.trans (hcp.trans hp), hp.symm.trans (hpf.trans hf),
          wellFormed_expand hD s b hwp, hfuture⟩
      simp only [Value.expandFn]
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcl hnew.toBC_closed ?_⟩
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hcomp.toShape
          | true => simpa only [Value.toBC, BC.Ty.shape] using hcomp.toShape
      | true => simpa only [Value.toBC, BC.Ty.shape] using hchild.toShape
  | resBorrow res ℓ α₀ α tp ts β₀ β tf₀ tf =>
      have hbc := hw.toBC
      have hbcl := hw.toBC_closed
      obtain ⟨hpf, hwp, hwf, hfpin, hwfpin, hts⟩ := hw
      have hp := (metadata_compat s b tp hwp.toV).symm
      have hf := (metadata_compat s b tf hwf.toV).symm
      have hf₀ := (metadata_compat s b tf₀ hwfpin.toV).symm
      obtain ⟨hcurrent, hcomp⟩ := futures_weak_compat hD ⟨hwp, hts⟩ s b
      have hnew : (Value.resBorrow res ℓ α₀ α (tp.expandFn s b)
          (ts.map (BC.Ty.expandFn s b)) β₀ β (tf₀.expandFn s b) (tf.expandFn s b)).WeakWellFormed
          D Δ :=
        ⟨hp.symm.trans (hpf.trans hf), hcurrent.1,
          wellFormed_expand hD s b hwf, hf.symm.trans (hfpin.trans hf₀),
          wellFormed_expand hD s b hwfpin, hcurrent.2⟩
      simp only [Value.expandFn]
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcl hnew.toBC_closed ?_⟩
      cases res with
      | false =>
          simp only [Value.toBC, BC.Ty.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.toShape hcomp.toShape
      | true =>
          simp only [Value.toBC, BC.Ty.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.toShape hcomp.toShape
  | activatedResLoan α tp tc β tf v =>
      have hbc := hw.toBC
      have hbcl := hw.toBC_closed
      obtain ⟨hpc₀, hpf₀, hwp₀, hwc₀, hwf₀, hα₀, hβ₀⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw.1
      have hp := (metadata_compat s b tp hwp₀.toV).symm
      have hc := (metadata_compat s b tc hwc₀.toV).symm
      have hf := (metadata_compat s b tf hwf₀.toV).symm
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hw.2.1
      have hnewBC : (BC.Ty.resLoan α (tp.expandFn s b) (tc.expandFn s b)
          β (tf.expandFn s b)).WellFormed D Δ.toBC :=
        BC.Ty.WellFormed.resLoan_iff.mpr
          ⟨hp.symm.trans (hpc₀.trans hc), hp.symm.trans (hpf₀.trans hf),
            wellFormed_expand hD s b hwp₀, wellFormed_expand hD s b hwc₀,
            wellFormed_expand hD s b hwf₀, hα₀, hβ₀⟩
      have hnew : (Value.activatedResLoan α (tp.expandFn s b) (tc.expandFn s b)
          β (tf.expandFn s b) (v.expandFn s b)).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent, hchild.symm.trans (hw.2.2.trans (repr_loan_compat hf))⟩
      simp only [Value.expandFn]
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcl hnew.toBC_closed ?_⟩
      simpa only [Value.toBC, BC.Ty.shape] using hc.toShape
  | activatedResBorrow α tp β tf v =>
      have hbc := hw.toBC
      have hbcl := hw.toBC_closed
      obtain ⟨hpf₀, hwp₀, hwf₀, hα₀, hβ₀⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hw.1
      have hp := (metadata_compat s b tp hwp₀.toV).symm
      have hf := (metadata_compat s b tf hwf₀.toV).symm
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hw.2.1
      have hnewBC : (BC.Ty.resBorrow α (tp.expandFn s b)
          β (tf.expandFn s b)).WellFormed D Δ.toBC :=
        BC.Ty.WellFormed.resBorrow_iff.mpr
          ⟨hp.symm.trans (hpf₀.trans hf), wellFormed_expand hD s b hwp₀,
            wellFormed_expand hD s b hwf₀, hα₀, hβ₀⟩
      have hnew : (Value.activatedResBorrow α (tp.expandFn s b)
          β (tf.expandFn s b) (v.expandFn s b)).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent, hchild.symm.trans (hw.2.2.trans (.mutBorrow rfl rfl hf hp))⟩
      simp only [Value.expandFn]
      refine ⟨hnew, BC.Compat.ofShapeRec hbc hnew.toBC hbcl hnew.toBC_closed ?_⟩
      simp only [Value.toBC, BC.Ty.shape]
      exact congrArg₂ BC.Shape.mutBorrow hf.toShape hp.toShape
  | cyclicResLoan vis ℓ Α_c β₀ β tf ts v =>
      obtain ⟨hcurrent, hchild⟩ := weak_compat hD s b v hw.1
      obtain ⟨hfuture, hcomp⟩ := futures_weak_compat hD hw.2 s b
      simp only [Value.expandFn]
      refine ⟨⟨hcurrent, hfuture⟩, ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true =>
          simp only [Value.toBC]
          exact repr_loan_compat (α := some β) (β := some β) hcomp
  | cyclicResBorrow ℓ Α_c β₀ β tf₀ tf tp ts =>
      have hf := (metadata_compat s b tf hw.2.1.toV).symm
      have hf₀ := (metadata_compat s b tf₀ hw.2.2.2.1.toV).symm
      have hp := (metadata_compat s b tp hw.2.2.2.2.1.toV).symm
      obtain ⟨hcurrent, hcomp⟩ := futures_weak_compat hD hw.2.2.2.2 s b
      simp only [Value.expandFn, Value.toBC]
      exact ⟨⟨hf.symm.trans (hw.1.trans hp),
        wellFormed_expand hD s b hw.2.1, hf.symm.trans (hw.2.2.1.trans hf₀),
        wellFormed_expand hD s b hw.2.2.2.1, hcurrent⟩,
        .mutBorrow rfl rfl hf hcomp⟩
  | adt T n cons αs ts vs =>
      obtain ⟨hnew, hcomp⟩ := values_weak_compat hD s b vs hw.2.1
      simp only [Value.expandFn]
      cases cons with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine adt_weak_compat hD hw (by rw [Option.map_map]; rfl) ?_
            (List.length_map ..).symm ?_ hnew hcomp ?_
          · intro Td hTd as θ he
            cases αs with
            | none => cases he
            | some h =>
                obtain ⟨as', θ'⟩ := h
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                obtain ⟨Td', hd', -, hα, -⟩ := hw.1
                cases hTd.unique hd'
                obtain ⟨-, ⟨αs₀, τs₀, rfl, h₁, h₂⟩, hwθ, hcθ⟩ := hα _ θ' rfl
                refine ⟨⟨αs₀, τs₀.map (BC.Ty.expandFn s b), by simp only [BC.Ty.expandFn],
                  h₁, by simpa using h₂⟩, wellFormed_expand hD s b hwθ, ?_⟩
                exact (metadata_compat s b _ hwθ.toV).trans
                  (adtHeader_compat_args hcθ rfl (by simp) fun j hj => by
                    simpa using (metadata_compat s b _ (hw.2.2 _ (List.getElem_mem hj)).toV).symm)
          · intro i hi
            simp only [List.getElem_map]
            exact (metadata_compat s b _ (((hw.2.2 _ (List.getElem_mem hi)))).toV).symm
          · intro τ hτ
            obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
            exact wellFormed_expand hD s b (hw.2.2 τ₀ h₀)
      | true =>
          simp only [↓reduceIte]
          exact adt_weak_compat hD hw rfl (fun _ _ _ _ he => by
            have hnone := hw.1.choose_spec.2.1.mp rfl
            rw [hnone] at he
            cases he) rfl (fun _ _ => .refl) hnew hcomp hw.2.2
  | variants T n ts vs V =>
      have hsrcL : (BC.Ty.variants T ts (V.set n (some (vs.map Value.toBC)))).WellFormedL D
          Δ.toBC := by simpa only [Value.toBC] using hw.toBC
      obtain ⟨hnew, hcomp⟩ := values_weak_compat hD s b vs hw.2.2
      obtain ⟨hnone, ⟨Td, hd, hn, hV, hf⟩, -⟩ := hw
      obtain ⟨-, ⟨Td', hd', -, hVlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV.toL
      obtain rfl := hd.unique hd'
      rw [List.length_set] at hVlen
      have hnV : n < V.length := hVlen ▸ hn
      have hlenvs := hcomp.length_eq
      simp only [List.length_map] at hlenvs
      have hV₁ := wellFormed_expand hD s b hV
      rw [BC.Ty.expandFn_variants, List.map_set] at hV₁
      have hV₂ := hV₁.variants_set_decl hD hd hn
      rw [List.set_set] at hV₂
      have hcompK : ∀ k (hk : k < vs.length),
          BC.Compat D vs[k].toBC ((vs.map (Value.expandFn s b))[k]'(by simpa using hk)).toBC := by
        intro k hk
        have h := hcomp.get (by simpa using hk) (by simpa using hk)
        simpa only [List.get_eq_getElem, List.getElem_map] using h
      simp only [Value.expandFn]
      refine ⟨⟨by rw [BC.Variants.lookup_map_optMap_eq_none]; exact hnone,
        ⟨Td, hd, hn, hV₂, fun τf he => ?_⟩, hnew⟩, ?_⟩
      · obtain ⟨hlen, hfc⟩ := hf τf he
        refine ⟨by simpa using hlen, fun k hk hk' => ?_⟩
        have hk₀ : k < vs.length := by simpa using hk
        exact (hcompK k hk₀).symm.trans (hfc k hk₀ hk')
      · simp only [Value.toBC]
        refine (BC.Compat.variants_of_fields hsrcL (by simp) (fun m υs hm => ?_)).symm
        by_cases hmn : m = n
        · subst hmn
          rw [BC.Variants.lookup_set_self (by simpa using hnV)] at hm
          cases hm
          refine ⟨vs.map Value.toBC, BC.Variants.lookup_set_self hnV, by simp, ?_⟩
          intro k hk hk'
          have hk₀ : k < vs.length := by simpa using hk'
          simpa only [List.getElem_map] using (hcompK k hk₀).symm
        · rw [BC.Variants.lookup_set_ne hmn] at hm
          obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hm
          refine ⟨υs₀, by rw [BC.Variants.lookup_set_ne hmn]; exact h₀, by simp, ?_⟩
          intro k hk hk'
          have hwk := hV.variants_inv.2 m υs₀ (by rw [BC.Variants.lookup_set_ne hmn]; exact h₀)
            k hk'
          simpa only [List.getElem_map] using metadata_compat s b _ hwk.toV
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.expandFn]
          exact ⟨hw, .refl⟩
      | some v =>
          obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.2.1
          simp only [Value.expandFn, Value.toBC]
          exact ⟨⟨hchild.symm.trans hw.1, hnew, hw.2.2⟩, .refl⟩
  | ifThenElse symbol bit v τ_i_0 τ =>
      obtain ⟨hnew, hchild⟩ := weak_compat hD s b v hw.1
      have hc := (metadata_compat s b τ hw.2.1.toV).symm
      have hi := (metadata_compat s b τ_i_0 hw.2.2.2.2.toV).symm
      have hview : BC.Compat D (Value.ifThenElse symbol bit v τ_i_0 τ).toBC v.toBC := by
        cases bit with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
            exact .ifThenElse rfl hw.2.2.1.symm (.refl)
        | true =>
            simp only [Value.toBC, ↓reduceIte]
            exact .ifThenElse rfl (.refl) hw.2.2.1.symm
      simp only [Value.expandFn]
      split
      · exact ⟨hnew, hview.trans hchild⟩
      · have hnewView : (Value.ifThenElse symbol bit (v.expandFn s b)
            (τ_i_0.expandFn s b) (τ.expandFn s b)).WeakWellFormed D Δ :=
          ⟨hnew, wellFormed_expand hD s b hw.2.1,
            hchild.symm.trans (hw.2.2.1.trans hc),
            hi.symm.trans (hw.2.2.2.1.trans hc), wellFormed_expand hD s b hw.2.2.2.2⟩
        have hout : BC.Compat D (Value.ifThenElse symbol bit (v.expandFn s b)
            (τ_i_0.expandFn s b) (τ.expandFn s b)).toBC (v.expandFn s b).toBC := by
          cases bit with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
              exact .ifThenElse rfl hnewView.2.2.1.symm (.refl)
          | true =>
              simp only [Value.toBC, ↓reduceIte]
              exact .ifThenElse rfl (.refl) hnewView.2.2.1.symm
        exact ⟨hnewView, hview.trans (hchild.trans hout.symm)⟩
termination_by sizeOf v

theorem values_weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolicId) (b : Bool) (vs : List Value) (hw : Values.WeakWellFormed D Δ vs) :
    Values.WeakWellFormed D Δ (vs.map (Value.expandFn s b)) ∧
      List.Forall₂ (BC.Compat D) (vs.map Value.toBC)
        ((vs.map (Value.expandFn s b)).map Value.toBC) := by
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
def selected (s : SymbolicId) : Value → Bool
  | .ifThenElse symbol _ _ _ _ => s == symbol
  | _ => false

def contract (s : SymbolicId) (v : Value) : PathElems → PathElems
  | [] => []
  | e :: P =>
      match v.childAt e with
      | none => e :: P
      | some child =>
          if selected s v then contract s child P else e :: contract s child P

private theorem selected_inv {s : SymbolicId} {v : Value} (hs : selected s v = true) :
    ∃ bit child τ_i_0 τ, v = .ifThenElse s bit child τ_i_0 τ := by
  cases v with
  | ifThenElse symbol bit child τ_i_0 τ =>
      simp only [selected, beq_iff_eq] at hs
      subst symbol
      exact ⟨bit, child, τ_i_0, τ, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | box | adt | bot | fnPtr | variants => cases hs

private theorem child_expand {s : SymbolicId} {b : Bool} {v : Value}
    (hs : selected s v = false) (e : PathElem) :
    (v.expandFn s b).childAt e = (v.childAt e).map (Value.expandFn s b) := by
  cases v with
  | ifThenElse symbol bit child τ_i_0 τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.expandFn, hne, Value.childAt]
  | deadMutBorrow α tp₀ tp tc₀ tc ov | deadShrBorrow α tp₀ tp ov | bot ov tp =>
      cases ov with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.expandFn, Value.childAt]
      | some v =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.expandFn, Value.childAt]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | variants =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.expandFn, Value.childAt, List.getElem?_map]

private theorem child_size {v child : Value} {e : PathElem}
    (hc : v.childAt e = some child) : sizeOf child < sizeOf v := by
  have hr : Read v [e] child := Read.cons_iff.mpr ⟨child, hc, .base rfl rfl⟩
  cases hr with
  | base he => cases he
  | var hv he hr | derefBox hv he hr | derefMutBorrow hv he hr
  | cyclicMutBorrow hv he hr | pinnedMutBorrow hv he hr
  | virtualMutLoan hv he hr | fakeMutLoan hv he hr | bot hv he hr | shrLoan hv he hr
  | deadMutBorrow hv he hr | deadShrBorrow hv he hr
  | activatedResBorrow hv he hr | resLoan hv he hr | activatedResLoan hv he hr
  | cyclicResLoan hv he hr | ifThenElse hv he hr =>
      subst hv
      have hnil := List.cons.inj he
      have ho := hr.det (.base hnil.2.symm rfl)
      subst child
      simp +arith
  | fieldTuple hv hi he hr | fieldAdt hv hi he hr | fieldVariants hv hi he hr =>
      subst hv
      have hnil := List.cons.inj he
      have ho := hr.det (.base hnil.2.symm rfl)
      subst child
      have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? hi)
      simp
      omega

private theorem selected_child {s : SymbolicId} {v child : Value} {e : PathElem}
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
theorem read_forward {v out : Value} {P : PathElems} (s : SymbolicId) (b : Bool)
    (hr : Read v P out) :
    Read (v.expandFn s b) (contract s v P) (out.expandFn s b) := by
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
          refine ⟨child.expandFn s b, ?_, ih hchildRead⟩
          rw [child_expand hs, hc]
          rfl
      | true =>
          obtain ⟨bit, τ_i_0, τ, rfl, rfl⟩ := selected_child hs hc
          simpa only [Value.expandFn, contract, Value.childAt, selected,
            beq_self_eq_true, ↓reduceIte] using ih hchildRead

/-- Every target read comes from a source node whose own wrapper is retained.
    Deleted conditional roots are skipped rather than mistaken for endpoints. -/
theorem read_back {v out : Value} {Q : PathElems} (s : SymbolicId) (b : Bool)
    (hr : Read (v.expandFn s b) Q out) :
    ∃ P source, Read v P source ∧ contract s v P = Q ∧
      out = source.expandFn s b ∧ selected s source = false := by
  cases hs : selected s v with
  | true =>
      obtain ⟨bit, child, τ_i_0, τ, rfl⟩ := selected_inv hs
      simp only [Value.expandFn, ↓reduceIte] at hr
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
theorem contract_append {v out : Value} {P : PathElems} (s : SymbolicId)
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

private theorem endpoint_not_selected {s : SymbolicId} {v : Value}
    (h : v.loanId ≠ none ∨ v.mutBorrowId ≠ none) : selected s v = false := by
  cases hs : selected s v with
  | false => rfl
  | true =>
      obtain ⟨bit, child, τ_i_0, τ, rfl⟩ := selected_inv hs
      simp [Value.loanId, Value.mutBorrowId] at h

theorem heads {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ)
    (s : SymbolicId) (b : Bool) (hs : selected s v = false) :
    WeakHeads.loan v = WeakHeads.loan (v.expandFn s b) ∧
      WeakHeads.borrow v = WeakHeads.borrow (v.expandFn s b) := by
  cases v with
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simp only [Value.expandFn, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.1.toV).toShape]
      trivial
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      simp only [Value.expandFn, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.2.1.toV).toShape]
      trivial
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      have hc := (weak_compat hD s b v hw.2.2.1).2.toShape
      simp only [Value.expandFn, WeakHeads.loan, WeakHeads.borrow, ← hc]
      trivial
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 tp tc v =>
      simp only [Value.expandFn, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b tp hw.2.2.2.1.toV).toShape]
      trivial
  | resBorrow res ℓ α₀ α τ ts β₀ β tf₀ tf =>
      simp only [Value.expandFn, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.1.toV).toShape]
      trivial
  | cyclicResBorrow ℓ Α_c β₀ β tf₀ tf τ ts =>
      simp only [Value.expandFn, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.2.2.2.1.toV).toShape]
      trivial
  | resLoan res ℓ α₀ α tp v vis β₀ β τ ts =>
      simp only [Value.expandFn, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.2.2.2.1.toV).toShape]
      trivial
  | cyclicResLoan vis ℓ Α_c β₀ β τ ts v =>
      simp only [Value.expandFn, WeakHeads.loan, WeakHeads.borrow,
        (metadata_compat s b τ hw.2.1.toV).toShape]
      trivial
  | ifThenElse symbol bit child τ_i_0 τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      simp [Value.expandFn, hne, WeakHeads.loan, WeakHeads.borrow]
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov tp =>
      cases ov with
      | none => simp [Value.expandFn, WeakHeads.loan, WeakHeads.borrow]
      | some v => simp [Value.expandFn, WeakHeads.loan, WeakHeads.borrow]
  | lit | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | activatedResBorrow | activatedResLoan | box | adt | fnPtr | variants =>
      simp [Value.expandFn, WeakHeads.loan, WeakHeads.borrow]

theorem bindings_expand (s : SymbolicId) (b : Bool) (Ω : Env) :
    (Ω.expandFn s b).bindings =
      Ω.bindings.map (fun p => (p.1, p.2.expandFn s b)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e elems ih =>
          cases e with
          | frame =>
              simpa only [Env.expandFn, Env.bindings, List.map_cons,
                List.filterMap_cons_none] using ih
          | binding binder v =>
              simpa only [Env.expandFn, Env.bindings, List.map_cons,
                List.filterMap_cons, List.cons.injEq, true_and] using ih

theorem lookup_expand (s : SymbolicId) (b : Bool) (Ω : Env) (i : Nat) :
    (Ω.expandFn s b).lookup i = (Ω.lookup i).map (Value.expandFn s b) := by
  simp only [Env.lookup, bindings_expand, List.getElem?_map, Option.map_map]
  rfl

def envContract (s : SymbolicId) (Ω : Env) (π : Path) : Path :=
  ⟨π.pos, match Ω.lookup π.pos with
    | some v => contract s v π.projs
    | none => π.projs⟩

theorem envRead_forward {Ω : Env} {π : Path} {v : Value}
    (s : SymbolicId) (b : Bool) (hr : EnvRead Ω π v) :
    EnvRead (Ω.expandFn s b) (envContract s Ω π) (v.expandFn s b) := by
  cases hr with
  | base hl hr =>
      rename_i root
      refine .base (v₀ := root.expandFn s b) ?_ ?_
      · simp only [envContract, lookup_expand, hl, Option.map_some]
      · simpa only [envContract, hl] using read_forward s b hr

theorem envRead_back {Ω : Env} {ρ : Path} {w : Value}
    (s : SymbolicId) (b : Bool) (hr : EnvRead (Ω.expandFn s b) ρ w) :
    ∃ π v, EnvRead Ω π v ∧ envContract s Ω π = ρ ∧
      w = v.expandFn s b ∧ selected s v = false := by
  cases hr with
  | base hl hr =>
      rw [lookup_expand] at hl
      obtain ⟨root, hroot, he⟩ := Option.map_eq_some_iff.mp hl
      subst he
      obtain ⟨P, v, hread, hP, hw, hs⟩ := read_back s b hr
      refine ⟨⟨ρ.pos, P⟩, v, .base hroot hread, ?_, hw, hs⟩
      simp only [envContract, hroot, hP]

theorem env_weakWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Ω.WeakWellFormed D Δ Γ) (s : SymbolicId) (b : Bool) :
    (Ω.expandFn s b).WeakWellFormed D Δ Γ := by
  have hbindings : ∀ p ∈ (Ω.expandFn s b).bindings, p.2.WeakWellFormed D Δ := by
    intro p hp
    rw [bindings_expand] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (weak_compat hw.declsWf s b q.2 (hw.bindingsWf q hq)).1
  apply hw.relocate_heads hbindings (fun π ρ => envContract s Ω π = ρ)
  · intro π v hr hv
    exact ⟨envContract s Ω π, v.expandFn s b, envRead_forward s b hr, rfl,
      heads hw.declsWf (hw.read hr) s b (endpoint_not_selected hv)⟩
  · intro ρ w hr hendpoint
    obtain ⟨π, v, hread, he, rfl, hs⟩ := envRead_back s b hr
    exact ⟨π, v, hread, he, heads hw.declsWf (hw.read hread) s b hs⟩
  · intro π ρ ρ' v v' he he' hr hr' hv hv'
    exact he'.symm.trans he

private theorem cyclicMutLoan_source {s : SymbolicId} {b : Bool} {v : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {tf : BC.Ty}
    {ts : List BC.Ty} (hs : selected s v = false)
    (he : v.expandFn s b = .cyclicMutLoan vis ℓ Α_c α tf ts) :
    ∃ tf₀ ts₀, v = .cyclicMutLoan vis ℓ Α_c α tf₀ ts₀ := by
  cases v with
  | cyclicMutLoan vis₀ ℓ₀ Α₀ α₀ tf₀ ts₀ =>
      simp only [Value.expandFn, Value.cyclicMutLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, htf, hts⟩ := he
      exact ⟨tf₀, ts₀, rfl⟩
  | ifThenElse symbol bit child τ_i_0 τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      simp [Value.expandFn, hne] at he
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov tp =>
      cases ov with
      | none => simp [Value.expandFn] at he
      | some v => simp [Value.expandFn] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr | variants =>
      simp [Value.expandFn] at he

private theorem cyclicResBorrow_source {s : SymbolicId} {b : Bool} {v : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {g tf tp : BC.Ty}
    {ts : List BC.Ty} (hs : selected s v = false)
    (he : v.expandFn s b = .cyclicResBorrow ℓ Α_c β₀ β g tf tp ts) :
    ∃ g₀ tf₀ tp₀ ts₀, v = .cyclicResBorrow ℓ Α_c β₀ β g₀ tf₀ tp₀ ts₀ := by
  cases v with
  | cyclicResBorrow ℓ₁ Α₁ β₁ β' g₀ tf₀ tp₀ ts₀ =>
      simp only [Value.expandFn, Value.cyclicResBorrow.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, hg, htf, htp, hts⟩ := he
      exact ⟨g₀, tf₀, tp₀, ts₀, rfl⟩
  | ifThenElse symbol bit child τ_i_0 τ =>
      have hne : s ≠ symbol := by simpa only [selected, beq_eq_false_iff_ne] using hs
      simp [Value.expandFn, hne] at he
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov tp =>
      cases ov with
      | none => simp [Value.expandFn] at he
      | some v => simp [Value.expandFn] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr | variants =>
      simp [Value.expandFn] at he

private theorem contract_cons_prefix {s : SymbolicId} {v : Value}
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
    (s : SymbolicId) (hr : EnvRead Ω π v) (hs : selected s v = false)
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
theorem env_closedCycles {Ω : Env} (hclosed : Ω.ClosedCycles) (s : SymbolicId) (b : Bool) :
    (Ω.expandFn s b).ClosedCycles := by
  constructor
  · intro ρ vis ℓ A α tf ts hr
    obtain ⟨π, v, hread, hπ, he, hs⟩ := envRead_back s b hr
    obtain ⟨tf₀, ts₀, rfl⟩ := cyclicMutLoan_source hs he.symm
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, child, hb, hprefix⟩ := hclosed.1 hread
    refine ⟨envContract s Ω π_b, β, tp₀.expandFn s b, tp.expandFn s b, tc₀.expandFn s b,
      tc.expandFn s b, child.expandFn s b, ?_, ?_⟩
    · simpa only [Value.expandFn] using envRead_forward s b hb
    · rw [← hπ]
      exact owner_prefix s hb rfl hprefix
  · intro ρ ℓ A β₀ β g tf tp ts hr
    obtain ⟨π, v, hread, hπ, he, hs⟩ := envRead_back s b hr
    obtain ⟨g₀, tf₀, tp₀, ts₀, rfl⟩ := cyclicResBorrow_source hs he.symm
    obtain ⟨π_l, vis, β_l, tf_l, ts_l, child, hl, hprefix⟩ := hclosed.2 hread
    refine ⟨envContract s Ω π_l, vis, β_l, tf_l.expandFn s b,
      ts_l.map (BC.Ty.expandFn s b), child.expandFn s b, ?_, ?_⟩
    · simpa only [Value.expandFn] using envRead_forward s b hl
    · rw [← hπ]
      exact owner_prefix s hl rfl hprefix

end BorrowCheck.LLBCA.SymbolicExpansion
