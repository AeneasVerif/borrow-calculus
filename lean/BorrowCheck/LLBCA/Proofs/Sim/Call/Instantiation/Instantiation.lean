module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Signature
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.HR.WellFormedVOps
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem wellFormedL_names {D : BC.DeclCtx} {Δ₀ Δ₁ : BC.TyVarCtx}
    (hnames : Δ₀.names = Δ₁.names) (τ : BC.Ty) :
    τ.WellFormedL D Δ₀ → τ.WellFormedL D Δ₁ := by
  induction τ using BC.Ty.induct_open with
  | lit l => simp
  | symbolic s l => simp
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Ty.WellFormedL] at h ⊢
      exact ⟨h.1, ih₀ h.2.1, ih₁ h.2.2⟩
  | var a => simp [hnames]
  | tuple vs ih =>
      intro h
      simp only [BC.Ty.WellFormedL] at h ⊢
      exact fun v hv => ih v hv (h v hv)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Ty.WellFormedL] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [BC.Ty.WellFormedL] at h ⊢
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [BC.Ty.WellFormedL] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihf h.2.2⟩
  | shrBorrow α τ ih => simpa only [BC.Ty.WellFormedL] using ih
  | mutLoan α τ ih => simpa only [BC.Ty.WellFormedL] using ih
  | shrLoan α τ ih => simpa only [BC.Ty.WellFormedL] using ih
  | box τ ih => simpa only [BC.Ty.WellFormedL] using ih
  | bot τ ih => simpa only [BC.Ty.WellFormedL] using ih
  | adt T αs τs ih =>
      intro h
      simp only [BC.Ty.WellFormedL] at h ⊢
      exact ⟨h.1, fun v hv => ih v hv (h.2 v hv)⟩
  | cons T n τs υs iht ihv =>
      intro h
      simp only [BC.Ty.WellFormedL] at h ⊢
      exact ⟨fun v hv => iht v hv (h.1 v hv), h.2.1,
        fun v hv => ihv v hv (h.2.2 v hv)⟩
  | fnPtr n C τs τ _ _ ihopen =>
      intro h
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := BC.Ty.WellFormedL.fnPtr_iff.mp h
      obtain ⟨ihs, ih⟩ := ihopen 0 (βs.map some)
      exact BC.Ty.WellFormedL.fnPtr_iff.mpr
        ⟨βs, hlen, hC, fun v hv => ihs v hv (hτs v hv), ih hτ⟩
  | variants T τs V ihτ ihV =>
      intro h
      obtain ⟨hτs, hdata, hV⟩ := BC.Ty.WellFormedL.variants_iff.mp h
      exact BC.Ty.WellFormedL.variants_iff.mpr ⟨fun v hv => ihτ v hv (hτs v hv), hdata,
        fun υs hυs υ hυ => ihV υs hυs υ hυ (hV υs hυs υ hυ)⟩

private theorem adapter_wellFormedLayout {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {T_d : BC.TypeDecl} {αs : List (Option BC.LftVar)}
    {τs : List BC.Ty} {τ : BC.Ty}
    (hD : D.WellFormed) (hbinders : T_d.typeVars = f_d.binders.typeVars)
    (hαs : ∀ α ∈ αs, BC.LftVar.ClosedIn [] α)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hargsWF : ∀ τ ∈ τs, τ.WellFormedLayout D Δ)
    (hτ : τ.WellFormedLayout D f_d.tyVarCtx) :
    (τ.substDecl T_d αs τs).WellFormedLayout D Δ := by
  have hlen : T_d.typeVars.length ≤ τs.length := by
    simp [hbinders, BC.FunDecl.binders, hlenτ]
  have hvar : ∀ a ∈ f_d.tyVarCtx.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ.names := by
    intro a ha
    left
    simpa [BC.FunDecl.tyVarCtx, BC.TypeDecl.boundTypeVars, hbinders, BC.FunDecl.binders]
      using ha
  exact (BC.Ty.WellFormedLayout.substTy_of hD hlen hargsWF hvar τ hτ).of_eraseFree hD
    (BC.Ty.eraseFree_substDecl (fun v hv => (hargsWF v hv).closed _) τ αs hαs)

private theorem free_LC {αs : List Lifetime} :
    ∀ α ∈ αs.map (fun α => some (BC.LftVar.free α)), BC.LftVar.ClosedIn [] α := by
  intro α hα
  obtain ⟨β, -, rfl⟩ := List.mem_map.mp hα
  trivial

/-- The new Eval-Call type-WF premise transports all declared types. This
    declaration substitution intentionally erases unbound layout lifetimes. -/
theorem substFunDecl_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {αs : List Lifetime} {τs : List BC.Ty} {τ : BC.Ty}
    (hD : D.WellFormed) (hlenτ : τs.length = f_d.typeVars.length)
    (hargsWF : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hτ : τ.WellFormed D f_d.tyVarCtx) :
    (τ.substFunDecl f_d αs τs).WellFormed D Δ :=
  (adapter_wellFormedLayout hD rfl free_LC hlenτ (fun v hv => (hargsWF v hv).toLayout)
    hτ.toLayout).toWF

/-- Total substitution preserves the well-formedness of layouts, including local layout
    lifetimes outside the signature. Enumerating their complete finite support lets the
    existing declaration-substitution theorem apply without erasure. -/
theorem subst_wellFormedLayout {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {τs : List BC.Ty} {τ : BC.Ty}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hargsWF : ∀ τ ∈ τs, τ.WellFormedLayout D Δ)
    (hτ : τ.WellFormedLayout D f_d.tyVarCtx)
    (hscope : τ.allTypeVars ⊆ f_d.typeVars.toFinset) :
    (τ.subst σ).WellFormedLayout D Δ := by
  classical
  let T_d : BC.TypeDecl :=
    { f_d.binders with
      lifetimes := τ.fullLifetimes.toList.map (fun α => ⟨α, .invariant⟩) }
  let αs := τ.fullLifetimes.toList.map (fun α => some (BC.LftVar.free (σ.applyLft α)))
  have hnames : (T_d.lifetimes.map BC.LftBinder.name).Nodup := by
    simpa [T_d, Function.comp_def] using Finset.nodup_toList τ.fullLifetimes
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
  refine adapter_wellFormedLayout hD rfl (fun α hα => ?_) hlenτ hargsWF hτ
  obtain ⟨β, -, rfl⟩ := List.mem_map.mp hα
  trivial

/-- Actual total substitution also preserves WF, including local layout
    lifetimes outside the signature (`subst_wellFormedLayout`). -/
theorem subst_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {τs : List BC.Ty} {τ : BC.Ty}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hargsWF : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hτ : τ.WellFormed D f_d.tyVarCtx)
    (hscope : τ.allTypeVars ⊆ f_d.typeVars.toFinset) :
    (τ.subst σ).WellFormed D Δ :=
  (subst_wellFormedLayout hD hnd hlenτ hσty (fun v hv => (hargsWF v hv).toLayout) hτ.toLayout
    hscope).toWF

/-- The two call substitutions of a signature type are layout equivalent (they differ at
    most in the lifetimes of the layout annotations,
    `subst_erase_eq_substFunDecl_of_signature`), and both are well formed. -/
theorem subst_layoutEquivalent_substFunDecl_of_signature {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {τ : BC.Ty} (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hlenτ : τs.length = f_d.typeVars.length)
    (hargsWF : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hτ : τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output]) :
    BC.Ty.LayoutEquivalent D (τ.subst σ) (τ.substFunDecl f_d αs τs) ∧
      (τ.subst σ).WellFormed D Δ ∧ (τ.substFunDecl f_d αs τs).WellFormed D Δ := by
  have hwτ : τ.WellFormed D f_d.tyVarCtx := BC.FunDecl.WellFormed.typesWf hwf τ (by
    simp only [List.map_append, List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
    rcases hτ with ⟨p, hp, rfl⟩ | rfl
    · exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
    · exact Or.inr rfl)
  have hw₁ := subst_wellFormed hD hwf.2.1 hlenτ hσty hargsWF hwτ (hwf.2.2.2.2.1 τ hτ).2
  have hw₂ := substFunDecl_wellFormed (αs := αs) hD hlenτ hargsWF hwτ
  obtain ⟨he, ha⟩ := subst_erase_eq_substFunDecl_of_signature hwf hσlft hσty hτ
  exact ⟨BC.Ty.LayoutEquivalent.of_erase hD hw₁.toLayout hw₂.toLayout he ha, hw₁, hw₂⟩

/-- `declared_types_subst_wellFormed` for layouts. -/
theorem declared_types_subst_wellFormedLayout {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {τs : List BC.Ty}
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hargsWF : ∀ τ ∈ τs, τ.WellFormedLayout D Δ) :
    ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      (τ.subst σ).WellFormedLayout D Δ := by
  have hall := BC.FunDecl.WellFormed.typesWf hwf
  rcases hwf with ⟨-, ht, -, -, hsig, hlocals, -⟩
  intro τ hτ
  apply subst_wellFormedLayout hD ht hlenτ hσty hargsWF (hall τ hτ).toLayout
  simp only [List.map_append, List.mem_append, List.mem_singleton] at hτ
  rcases hτ with (hin | hlocal) | rfl
  · exact (hsig τ (List.mem_append_left _ hin)).2
  · exact hlocals τ hlocal
  · exact (hsig f_d.output (List.mem_append_right _ (List.mem_singleton_self _))).2

/-- Every input, local and output annotation used by envCall is well formed
    under caller type variables after the actual positional substitution. -/
theorem declared_types_subst_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {τs : List BC.Ty}
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hargsWF : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      (τ.subst σ).WellFormed D Δ := fun τ hτ =>
  (declared_types_subst_wellFormedLayout hD hwf hlenτ hσty (fun v hv => (hargsWF v hv).toLayout)
    τ hτ).toWF

end BorrowCheck.LLBCA.Call

end
