module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Signature
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.HR.WellFormedVOps

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem wellFormedL_names {D : BC.DeclCtx} {Δ₀ Δ₁ : BC.TyVarCtx}
    (hnames : Δ₀.names = Δ₁.names) (τ : BC.Value) :
    τ.WellFormedL D Δ₀ → τ.WellFormedL D Δ₁ := by
  induction τ using BC.Value.induct_open with
  | lit l => simp
  | symbolic s l => simp
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Value.WellFormedL] at h ⊢
      exact ⟨h.1, ih₀ h.2.1, ih₁ h.2.2⟩
  | var a => simp [hnames]
  | tuple vs ih =>
      intro h
      simp only [BC.Value.WellFormedL] at h ⊢
      exact fun v hv => ih v hv (h v hv)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.WellFormedL] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [BC.Value.WellFormedL] at h ⊢
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [BC.Value.WellFormedL] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihf h.2.2⟩
  | shrBorrow α τ ih => simpa only [BC.Value.WellFormedL] using ih
  | mutLoan α τ ih => simpa only [BC.Value.WellFormedL] using ih
  | shrLoan α τ ih => simpa only [BC.Value.WellFormedL] using ih
  | box τ ih => simpa only [BC.Value.WellFormedL] using ih
  | bot τ ih => simpa only [BC.Value.WellFormedL] using ih
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.WellFormedL] at h ⊢
      exact ⟨h.1, fun v hv => ih v hv (h.2 v hv)⟩
  | cons T n τs υs iht ihv =>
      intro h
      simp only [BC.Value.WellFormedL] at h ⊢
      exact ⟨fun v hv => iht v hv (h.1 v hv), h.2.1,
        fun v hv => ihv v hv (h.2.2 v hv)⟩
  | fnPtr n C τs τ _ _ ihopen =>
      intro h
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := BC.Value.WellFormedL.fnPtr_iff.mp h
      obtain ⟨ihs, ih⟩ := ihopen 0 (βs.map some)
      exact BC.Value.WellFormedL.fnPtr_iff.mpr
        ⟨βs, hlen, hC, fun v hv => ihs v hv (hτs v hv), ih hτ⟩

private theorem wellFormed_names {D : BC.DeclCtx} {Δ₀ Δ₁ : BC.TyVarCtx}
    (hnames : Δ₀.names = Δ₁.names) (τ : BC.Value)
    (h : τ.WellFormed D Δ₀) : τ.WellFormed D Δ₁ := by
  induction h with
  | lit he => exact .lit he
  | var he ha => exact .var he (hnames ▸ ha)
  | tuple he _ ih => exact .tuple he ih
  | adt he hd hα hτ _ ih => exact .adt he hd hα hτ ih
  | cons he _ hd hτ hn hlen hc _ iha ihf => exact .cons he iha hd hτ hn hlen hc ihf
  | box he _ ih => exact .box he ih
  | mutBorrow he hc _ _ ihp ihc => exact .mutBorrow he hc ihp ihc
  | shrBorrow he _ ih => exact .shrBorrow he ih
  | mutLoan he _ ih => exact .mutLoan he ih
  | shrLoan he _ ih => exact .shrLoan he ih
  | resBorrow he hc _ _ ihp ihf => exact .resBorrow he hc ihp ihf
  | resLoan he hpc hpf _ _ _ ihp ihc ihf => exact .resLoan he hpc hpf ihp ihc ihf
  | bot he _ ih => exact .bot he ih
  | symbolic he => exact .symbolic he
  | ifThenElse he hc _ _ ih₀ ih₁ => exact .ifThenElse he hc ih₀ ih₁
  | fnPtr he hlen hC _ _ ihs ih => exact .fnPtr he hlen hC ihs ih

private theorem adapter_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {T_d : BC.TypeDecl} {αs : List (Option BC.LftVar)}
    {τs : List BC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hbinders : T_d.typeVars = f_d.binders.typeVars)
    (hαs : ∀ α ∈ αs, BC.LftVar.ClosedIn [] α)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hargsWF : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hτ : τ.WellFormed D f_d.tyVarCtx) :
    (τ.substDecl T_d αs τs).WellFormed D Δ := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

private theorem free_LC {αs : List Lifetime} :
    ∀ α ∈ αs.map (fun α => some (BC.LftVar.free α)), BC.LftVar.ClosedIn [] α := by
  intro α hα
  obtain ⟨β, -, rfl⟩ := List.mem_map.mp hα
  trivial

/-- The new Eval-Call type-WF premise transports all declared types. This
    declaration substitution intentionally erases unbound layout lifetimes. -/
theorem substFunDecl_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {αs : List Lifetime} {τs : List BC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hlenτ : τs.length = f_d.typeVars.length)
    (hargsWF : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hτ : τ.WellFormed D f_d.tyVarCtx) :
    (τ.substFunDecl f_d αs τs).WellFormed D Δ :=
  adapter_wellFormed hD rfl free_LC hlenτ hargsWF hτ

/-- Actual total substitution also preserves WF, including local layout
    lifetimes outside the signature. Enumerating their complete finite support
    lets the existing declaration-substitution theorem apply without erasure. -/
theorem subst_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hargsWF : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hτ : τ.WellFormed D f_d.tyVarCtx)
    (hscope : τ.typeVars ⊆ f_d.typeVars.toFinset) :
    (τ.subst σ).WellFormed D Δ := by
  classical
  let T_d : BC.TypeDecl :=
    { f_d.binders with
      lifetimes := τ.allLifetimes.toList.map (fun α => ⟨α, .invariant⟩) }
  let αs := τ.allLifetimes.toList.map (fun α => some (BC.LftVar.free (σ.applyLft α)))
  have hnames : (T_d.lifetimes.map BC.LftBinder.name).Nodup := by
    simpa [T_d, Function.comp_def] using Finset.nodup_toList τ.allLifetimes
  have heq : τ.subst σ = τ.substDecl T_d αs τs := by
    apply subst_eq_substDecl_of_support
    · intro α hα
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hα)
      have hi' : i < T_d.lifetimes.length := by simpa [T_d] using hi
      have hlookup := BC.TypeDecl.lftArg_getElem (αs := αs) hnames hi'
      simpa [T_d, αs, List.getElem?_eq_getElem hi] using hlookup
    · intro a ha
      exact tyArg_of_signature hnd hσty (List.mem_toFinset.mp (hscope ha))
  rw [heq]
  refine adapter_wellFormed hD rfl (fun α hα => ?_) hlenτ hargsWF hτ
  obtain ⟨β, -, rfl⟩ := List.mem_map.mp hα
  trivial

private theorem adapter_wellFormedV {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {T_d : BC.TypeDecl} {αs : List (Option BC.LftVar)}
    {τs : List BC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hbinders : T_d.typeVars = f_d.binders.typeVars)
    (hαs : ∀ α ∈ αs, BC.LftVar.ClosedIn [] α)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hargsWF : ∀ τ ∈ τs, τ.WellFormedV D Δ)
    (hτ : τ.WellFormedV D f_d.tyVarCtx) :
    (τ.substDecl T_d αs τs).WellFormedV D Δ := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

/-- `subst_wellFormed` outside the layout annotations. -/
theorem subst_wellFormedV {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hargsWF : ∀ τ ∈ τs, τ.WellFormedV D Δ)
    (hτ : τ.WellFormedV D f_d.tyVarCtx)
    (hscope : τ.typeVars ⊆ f_d.typeVars.toFinset) :
    (τ.subst σ).WellFormedV D Δ := by
  classical
  let T_d : BC.TypeDecl :=
    { f_d.binders with
      lifetimes := τ.allLifetimes.toList.map (fun α => ⟨α, .invariant⟩) }
  let αs := τ.allLifetimes.toList.map (fun α => some (BC.LftVar.free (σ.applyLft α)))
  have hnames : (T_d.lifetimes.map BC.LftBinder.name).Nodup := by
    simpa [T_d, Function.comp_def] using Finset.nodup_toList τ.allLifetimes
  have heq : τ.subst σ = τ.substDecl T_d αs τs := by
    apply subst_eq_substDecl_of_support
    · intro α hα
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hα)
      have hi' : i < T_d.lifetimes.length := by simpa [T_d] using hi
      have hlookup := BC.TypeDecl.lftArg_getElem (αs := αs) hnames hi'
      simpa [T_d, αs, List.getElem?_eq_getElem hi] using hlookup
    · intro a ha
      exact tyArg_of_signature hnd hσty (List.mem_toFinset.mp (hscope ha))
  rw [heq]
  refine adapter_wellFormedV hD rfl (fun α hα => ?_) hlenτ hargsWF hτ
  obtain ⟨β, -, rfl⟩ := List.mem_map.mp hα
  trivial

/-- Every input, local and output annotation used by envCall is well formed
    under caller type variables after the actual positional substitution. -/
theorem declared_types_subst_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value}
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hargsWF : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      (τ.subst σ).WellFormed D Δ := by
  rcases hwf with ⟨hl, ht, hn, ho, hsig, hlocals, hm, hf, hcall, hc, hall, hne, hmov⟩
  intro τ hτ
  apply subst_wellFormed hD ht hlenτ hσty hargsWF (hall τ hτ)
  simp only [List.map_append, List.mem_append, List.mem_singleton] at hτ
  rcases hτ with (hin | hlocal) | rfl
  · exact (hsig τ (List.mem_append_left _ hin)).2
  · exact hlocals τ hlocal
  · exact (hsig f_d.output (List.mem_append_right _ (List.mem_singleton_self _))).2

end BorrowCheck.LLBCA.Call

end
