module

public import BorrowCheck.LLBC.Proofs.Sim.Reorg.EndLifetimes
public import BorrowCheck.LLBCA.Proofs.RelabelLayout

/-!
# Reorg-RelabelLayout is invisible in LLBC

The LLBC conversion compares the layout annotations of an LLBCα value (bottom
annotations, constructor type arguments, stored types) only up to compatibility
after the layout substitution, or up to lifetimes for function pointers. Layout
relabeling keeps every annotation up to free lifetimes, so the converted LLBC
environment is unchanged.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Types equal up to free lifetimes are compatible after the layout substitution. -/
private theorem layout_compat_of_eraseFree {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {τ τ' : BC.Value} (hw : τ.WellFormed D Δ.toBC)
    (he : τ'.eraseFree = τ.eraseFree)
    (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D (τ.subst Δ.layoutSubst) (τ'.subst Δ.layoutSubst) :=
  Call.compat_layout hD hw.toL.arityOk (wf_compat_of_eraseFree hD hw he).2

private theorem relabel_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {τ : BC.Value}
    (hw : τ.WellFormed D Δ.toBC)
    (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D (τ.subst Δ.layoutSubst) ((relabelTy σ τ).subst Δ.layoutSubst) :=
  layout_compat_of_eraseFree hD hw (relabelTy_eraseFree σ τ)

/-- Erasing the lifetimes after a type substitution forgets the free lifetimes of the
    substituted type. -/
private theorem eraseLifetimes_subst_of_eraseFree {τ τ' : BC.Value} (s : BC.Subst)
    (he : τ'.eraseFree = τ.eraseFree) :
    (τ'.subst s).eraseLifetimes = (τ.subst s).eraseLifetimes := by
  rw [← BC.Value.eraseLifetimes_subst_mapOpt (fun _ => none) s τ',
    ← BC.Value.eraseLifetimes_subst_mapOpt (fun _ => none) s τ]
  exact congrArg (fun x => (BC.Value.subst s x).eraseLifetimes) he

theorem ToLLBC.relabelLayout {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (hr : ToLLBC D Δ v w) (hD : D.WellFormed) (hm : v.MemoryWf D Δ) (σ : Lifetime → Lifetime)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ToLLBC D Δ (v.relabelLayout σ) w := by
  induction hr with
  | ifThenElse hv hr ih =>
      subst hv
      simp only [Value.relabelLayout]
      exact .ifThenElse rfl (ih (hm.read (.ifThenElse rfl rfl (.base rfl rfl))))
  | resBorrow hv hc hw =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.relabelLayout]
      exact .resBorrow rfl ((relabel_compat hD σ ha.1).symm.trans hc) rfl
  | cyclicResBorrow hv hc hw =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.relabelLayout]
      exact .cyclicResBorrow rfl ((relabel_compat hD σ ha.1).symm.trans hc) rfl
  | activatedResBorrow hv hr ih =>
      subst hv
      simp only [Value.relabelLayout]
      exact .activatedResBorrow rfl (ih (hm.read (.activatedResBorrow rfl rfl (.base rfl rfl))))
  | activatedResLoan hv hr ih =>
      subst hv
      simp only [Value.relabelLayout]
      exact .activatedResLoan rfl (ih (hm.read (.activatedResLoan rfl rfl (.base rfl rfl))))
  | resLoan hv hr hc hw ih =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.relabelLayout]
      exact .resLoan rfl (ih (hm.read (.resLoan rfl rfl (.base rfl rfl))))
        ((relabel_compat hD σ ha.2.1).symm.trans hc) rfl
  | cyclicResLoan hv hr hc hw ih =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.relabelLayout]
      exact .cyclicResLoan rfl (ih (hm.read (.cyclicResLoan rfl rfl (.base rfl rfl))))
        ((relabel_compat hD σ ha.1).symm.trans hc) rfl
  | fnPtr hv hτs hw =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      refine .fnPtr rfl ?_ rfl
      rw [hτs, List.map_map]
      apply List.map_congr_left
      intro τ _
      exact (eraseLifetimes_subst_of_eraseFree _ (relabelTy_eraseFree σ τ)).symm
  | lit hv hw =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      exact .lit rfl rfl
  | var hv hr ih =>
      subst hv
      simp only [Value.relabelLayout]
      exact .var rfl (ih (hm.read (.var rfl rfl (.base rfl rfl))))
  | @tuple v w vs ws hv hw hlen hrs ih =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      rw [ToLLBC.cases_iff]
      refine ⟨ws, rfl, ?_⟩
      apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_map] using hlen)
      intro i hi hiw
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      have hmi := hm.read (.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl))
      simpa only [List.get_eq_getElem, List.getElem_map] using ih i hiv hmi
  | mutLoan hv hc hw =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .mutLoan rfl ((relabel_compat hD σ ha.1).symm.trans hc) rfl
  | mutBorrow hv hr hw ih =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      exact .mutBorrow rfl (ih (hm.read (.derefMutBorrow rfl rfl (.base rfl rfl)))) rfl
  | deadMutBorrow hv hc hw =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      have ht := hm.root.layout.bcWf
      simp only [Value.toBC] at ht
      refine .deadMutBorrow rfl ?_ rfl
      simpa only [relabelTy] using (relabel_compat hD σ ht).symm.trans hc
  | cyclicMutLoan hv hc hw =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .cyclicMutLoan rfl ((relabel_compat hD σ ha.1).symm.trans hc) rfl
  | cyclicMutBorrow hv hc hr hw ih =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      have ht := hm.root.layout.bcWf
      simp only [Value.toBC] at ht
      refine .cyclicMutBorrow rfl ?_ (ih (hm.read (.cyclicMutBorrow rfl rfl (.base rfl rfl)))) rfl
      simpa only [relabelTy] using (relabel_compat hD σ ht).symm.trans hc
  | virtualMutLoan hv hr ih =>
      subst hv
      simp only [Value.relabelLayout]
      exact .virtualMutLoan rfl (ih (hm.read (.virtualMutLoan rfl rfl (.base rfl rfl))))
  | fakeMutLoan hv hr ih =>
      subst hv
      simp only [Value.relabelLayout]
      exact .fakeMutLoan rfl (ih (hm.read (.fakeMutLoan rfl rfl (.base rfl rfl))))
  | shrLoan hv hr hw ih =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      exact .shrLoan rfl (ih (hm.read (.shrLoan rfl rfl (.base rfl rfl)))) rfl
  | shrBorrow hv hc hw =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .shrBorrow rfl ((relabel_compat hD σ ha.2).symm.trans hc) rfl
  | deadShrBorrow hv hc hw =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      have ht := hm.root.layout.bcWf
      simp only [Value.toBC] at ht
      refine .deadShrBorrow rfl ?_ rfl
      simpa only [relabelTy] using (relabel_compat hD σ ht).symm.trans hc
  | box hv hr hw ih =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      exact .box rfl (ih (hm.read (.derefBox rfl rfl (.base rfl rfl)))) rfl
  | @adt v w T tag cons αs ts ts_l vs ηs τ_h_0? ws hv hlent hlenv hts hvs hw ih =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      obtain ⟨hlen', -, hcargs⟩ :=
        list_wf_compat_of_eraseFree hD ha.1 (relabelArgs_eraseFree σ cons ts)
      refine .adt rfl (hlen'.trans hlent) (by simpa only [List.length_map] using hlenv) ?_ ?_ rfl
      · intro i hi
        have hit : i < ts.length := hlen' ▸ hi
        exact (Call.compat_layout hD (ha.1 _ (List.getElem_mem hit)).toL.arityOk
          (hcargs i hit hi)).symm.trans (hts i hit)
      · intro i hi
        have hiv : i < vs.length := by simpa only [List.length_map] using hi
        have hmi := hm.read (.fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl))
        simpa only [List.getElem_map] using ih i hiv hmi
  | botNone hv hc hw =>
      subst hv; subst hw
      simp only [Value.relabelLayout]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .botNone rfl
        ((layout_compat_of_eraseFree hD ha.1 (substLifetimes_eraseFree σ _)).symm.trans hc) rfl
  | botSome hv hr ih =>
      subst hv
      simp only [Value.relabelLayout]
      exact .botSome rfl (ih (hm.read (.bot rfl rfl (.base rfl rfl))))

theorem EnvToLLBC.relabelLayout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (hr : EnvToLLBC D Δ Ω_r Ω_l)
    (hm : ReorgMemory D Δ Ω_r) (σ : Lifetime → Lifetime)
    (hΔc : Δ.TypesClosed := by types_closed) :
    EnvToLLBC D Δ (Ω_r.relabelLayout σ) Ω_l := by
  have hframes : (Ω_r.relabelLayout σ).frames = Ω_r.frames := by
    obtain ⟨es⟩ := Ω_r
    clear hr hm
    induction es with
    | nil => rfl
    | cons e es ih =>
        cases e with
        | frame => simpa [Env.relabelLayout, Env.frames] using congrArg (List.cons true) ih
        | binding b v => simpa [Env.relabelLayout, Env.frames] using congrArg (List.cons false) ih
  apply EnvToLLBC.of_frames_bindings
  · rw [hframes]
    exact hr.frames
  · have hb := hr.bindings
    rw [Env.bindings_relabelLayout]
    apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_map] using hb.length_eq)
    intro i hi hi'
    have hiv : i < Ω_r.bindings.length := by simpa only [List.length_map] using hi
    obtain ⟨hbind, hvalue⟩ := hb.get hiv hi'
    have hmem : Ω_r.bindings[i].2.MemoryWf D Δ := hm.binding (List.getElem_mem hiv)
    simpa only [List.get_eq_getElem, List.getElem_map] using
      And.intro hbind (hvalue.relabelLayout hm.declsWf hmem σ)

end BorrowCheck.LLBCA

end
