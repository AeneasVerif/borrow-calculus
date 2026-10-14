module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyOperand
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyInstantiation
public import BorrowCheck.BC.Proofs.DeepTF.SubstEmpty

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem mapped_getElem {α β : Type} {f : α → β} {xs : List α}
    {i : Nat} {y : β} (h : (xs.map f)[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x = y := by
  cases hx : xs[i]? with
  | none => simp only [List.getElem?_map, hx, Option.map_none, reduceCtorEq] at h
  | some x =>
      exact ⟨x, rfl, by simpa only [List.getElem?_map, hx, Option.map_some,
        Option.some.injEq] using h⟩

private theorem orBound_rename {P_d P : Option BC.LftVar → Prop} {g : Lifetime → Lifetime}
    (hn : P_d none → P none) (hf : ∀ a, P_d (some (.free a)) → P (some (.free (g a))))
    {α : Option BC.LftVar} {A : List Nat} (h : BC.LftVar.orBound P_d α A) :
    BC.LftVar.orBound P (α.map (BC.LftVar.rename g)) A := by
  rcases α with _ | (a | b)
  · exact hn h
  · exact hf a h
  · exact h

/-- Substitution preserves callability (bound lifetimes being live), given that
    it maps live lifetimes to live lifetimes and callable type variables to
    callable types. -/
theorem callableAt_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx}
    {P_d P : Option BC.LftVar → Prop}
    (hn : P_d none → P none) :
    ∀ τ : BC.Value, ∀ (σ : BC.Subst) (A : List Nat),
      (∀ a, P_d (some (.free a)) → P (some (.free (σ.lft a)))) →
      (∀ a, BC.TyVarCallable Δ_d a → (σ.ty a).CallableAt D Δ (BC.LftVar.orBound P) A) →
      τ.CallableAt D Δ_d (BC.LftVar.orBound P_d) A →
      (τ.subst σ).CallableAt D Δ (BC.LftVar.orBound P) A := by
  intro τ
  induction τ using BC.Value.induct with
  | lit => intro _ _ _ _ _; simp only [BC.Value.subst, BC.Value.CallableAt]
  | var a =>
      intro σ A _ hv h
      simp only [BC.Value.CallableAt] at h
      simpa only [BC.Value.subst] using hv a h
  | tuple τs ih =>
      intro σ A hl hv h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt, List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ σ A hl hv (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro σ A hl hv h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt]
      exact ⟨orBound_rename hn hl h.1, ihp σ A hl hv h.2.1, ihc σ A hl hv h.2.2⟩
  | shrBorrow α τ ih =>
      intro σ A hl hv h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt]
      exact ⟨orBound_rename hn hl h.1, ih σ A hl hv h.2⟩
  | box τ ih =>
      intro σ A hl hv h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt]
      exact ih σ A hl hv h
  | adt T αs τs ih =>
      intro σ A hl hv h
      simp only [BC.Value.CallableAt] at h
      obtain ⟨T_d, hT, hC, hα, hτ⟩ := h
      simp only [BC.Value.subst, BC.Value.CallableAt]
      refine ⟨T_d, hT, hC, ?_, ?_⟩
      · intro β hβ
        obtain ⟨α, hα', rfl⟩ := List.mem_map.mp hβ
        exact orBound_rename hn hl (hα α hα')
      · intro τ' hτ'
        obtain ⟨τ, hτm, rfl⟩ := List.mem_map.mp hτ'
        exact ih τ hτm σ A hl hv (hτ τ hτm)
  | cons T n τs υs ihτ ihυ =>
      intro σ A hl hv h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt, List.mem_map]
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ σ A hl hv (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro σ A hl hv h
      have hv' : ∀ a, BC.TyVarCallable Δ_d a →
          (σ.shift.ty a).CallableAt D Δ (BC.LftVar.orBound P) (n :: A) :=
        fun a ha => BC.Value.CallableAt.shiftLft _ 0 A (n :: A) (BC.ShiftArities.zero n A)
          (hv a ha)
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt, List.mem_map]
      refine ⟨?_, ih σ.shift (n :: A) hl hv' h.2⟩
      rintro _ ⟨τ', hτ', rfl⟩
      exact ihs τ' hτ' σ.shift (n :: A) hl hv' (h.1 τ' hτ')
  | mutLoan =>
      intro _ _ _ _ h
      simp only [BC.Value.CallableAt] at h
  | shrLoan =>
      intro _ _ _ _ h
      simp only [BC.Value.CallableAt] at h
  | resLoan =>
      intro _ _ _ _ h
      simp only [BC.Value.CallableAt] at h
  | resBorrow =>
      intro _ _ _ _ h
      simp only [BC.Value.CallableAt] at h
  | bot =>
      intro _ _ _ _ h
      simp only [BC.Value.CallableAt] at h
  | symbolic =>
      intro _ _ _ _ h
      simp only [BC.Value.CallableAt] at h
  | ifThenElse =>
      intro _ _ _ _ h
      simp only [BC.Value.CallableAt] at h

/-- Renaming symbols preserves callability. -/
theorem callableAt_substSymbols {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {live : Option BC.LftVar → List Nat → Prop} (ρ : SymbolId → SymbolId) :
    ∀ (τ : BC.Value) {A : List Nat}, τ.CallableAt D Δ live A →
      (τ.substSymbols ρ).CallableAt D Δ live A := by
  intro τ
  induction τ using BC.Value.induct with
  | lit => intro _ _; simp only [BC.Value.substSymbols, BC.Value.CallableAt]
  | var => intro _ h; simpa only [BC.Value.substSymbols] using h
  | tuple τs ih =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt]
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt]
      exact ⟨h.1, ih h.2⟩
  | box τ ih =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt]
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
      obtain ⟨T_d, hT, hC, hα, hτ⟩ := h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt]
      refine ⟨T_d, hT, hC, hα, ?_⟩
      intro τ' hτ'
      obtain ⟨τ, hτm, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ hτm (hτ τ hτm)
  | cons T n τs υs ihτ ihυ =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map]
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map]
      refine ⟨?_, ih h.2⟩
      rintro _ ⟨τ', hτ', rfl⟩
      exact ihs τ' hτ' (h.1 τ' hτ')
  | mutLoan =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
  | shrLoan =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
  | resLoan =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
  | resBorrow =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
  | bot =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
  | symbolic =>
      intro _ h
      simp only [BC.Value.CallableAt] at h
  | ifThenElse =>
      intro _ h
      simp only [BC.Value.CallableAt] at h

/-- Callability does not depend on symbol names. -/
theorem callableAt_of_substSymbols {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {live : Option BC.LftVar → List Nat → Prop} (ρ : SymbolId → SymbolId) :
    ∀ (τ : BC.Value) {A : List Nat}, (τ.substSymbols ρ).CallableAt D Δ live A →
      τ.CallableAt D Δ live A := by
  intro τ
  induction τ using BC.Value.induct with
  | lit => intro _ _; simp only [BC.Value.CallableAt]
  | var => intro _ h; simpa only [BC.Value.substSymbols] using h
  | tuple τs ih =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map] at h
      simp only [BC.Value.CallableAt]
      exact fun τ hτ => ih τ hτ (h _ ⟨τ, hτ, rfl⟩)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
      simp only [BC.Value.CallableAt]
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
      simp only [BC.Value.CallableAt]
      exact ⟨h.1, ih h.2⟩
  | box τ ih =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
      simp only [BC.Value.CallableAt]
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
      obtain ⟨T_d, hT, hC, hα, hτ⟩ := h
      simp only [BC.Value.CallableAt]
      exact ⟨T_d, hT, hC, hα, fun τ hτm => ih τ hτm (hτ _ (List.mem_map_of_mem hτm))⟩
  | cons T n τs υs ihτ ihυ =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map] at h
      simp only [BC.Value.CallableAt]
      exact fun υ hυ => ihυ υ hυ (h _ ⟨υ, hυ, rfl⟩)
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map] at h
      simp only [BC.Value.CallableAt]
      exact ⟨fun τ' hτ' => ihs τ' hτ' (h.1 _ ⟨τ', hτ', rfl⟩), ih h.2⟩
  | mutLoan =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | shrLoan =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | resLoan =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | resBorrow =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | bot =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | symbolic =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | ifThenElse =>
      intro _ h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h

/-- A callee type is callable after instantiation when the caller checked the
    callability clause of every instantiated type parameter. -/
theorem callee_callable_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {Ξ Γ Γ' : BC.LftCtx}
    {v : BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true → τ.Callable D Δ Γ)
    (hcaller : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ' (σ.applyLft α))
    (h : v.Callable D f_d.tyVarCtx Ξ) : (v.subst σ).Callable D Δ Γ' := by
  unfold BC.Value.Callable at h ⊢
  rw [BC.LftLiveOrBound_eq_orBound] at h ⊢
  refine callableAt_subst (fun hα => hα.elim) v σ [] (fun a ha => hlive a ha) ?_ h
  · intro a ha
    simp only [BC.TyVarCallable, BC.FunDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
    rcases ha with ⟨i, hi, hm, he⟩ | ⟨i, hi, hf, he⟩ | ⟨i, hi, hcl, he⟩
    · have hc := congrArg BC.TyVarConstraint.capability he
      cases hc
    · have hc := congrArg BC.TyVarConstraint.capability he
      cases hc
    · injection he with hn hc
      have hget := hσ i _ (List.getElem?_eq_getElem hi)
      rw [← hn] at hget
      refine BC.Value.CallableAt.mono (fun α _ hα => ?_) _
        (hargs i _ hget (by simp [BC.FunDecl.callableClause, hcl]))
      rcases α with _ | (α | β)
      · exact hα.elim
      · exact hcaller α hα
      · exact hα

/-- A substitution whose types are closed on the type variables of a type is
    unchanged on it under a function-pointer binder. -/
theorem subst_shift_of_LC {σ : BC.Subst} {τ : BC.Value}
    (hσ : ∀ a ∈ τ.typeVars, (σ.ty a).LC []) : τ.subst σ.shift = τ.subst σ :=
  subst_congr_ty (σ := σ.shift) (σ' := σ) rfl (fun a ha =>
    BC.Value.shiftLft_of_LC (σ.ty a) [] 0 (hσ a ha) (Nat.zero_le _))

/-- Instantiating the signature of a declared function commutes with a
    substitution, at type arguments on whose type variables the substitution
    is closed. -/
theorem sig_subst {D : BC.DeclCtx} {Δ_d : BC.TyVarCtx} {σ : BC.Subst}
    (hD : D.WellFormed) {f : String} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    (n : Nat) (ℓs : List BC.LftVar) {τs : List BC.Value}
    (hlτ : τs.length = f_d.typeVars.length) (hτw : ∀ τ ∈ τs, τ.WellFormed D Δ_d)
    (hσ : ∀ a ∈ Δ_d.names, (σ.ty a).LC []) :
    (D.fnSig f n (ℓs.map some) τs).type.subst σ =
      (D.fnSig f n ((ℓs.map (BC.LftVar.rename σ.lft)).map some)
        (τs.map (BC.Value.subst σ))).type := by
  have hwdecl := (hD.2 f f_d hf).2.2.2.2.2.2.2.2.2.2.1
  have hlen : f_d.binders.typeVars.length ≤ τs.length := by
    simp only [BC.FunDecl.binders, List.length_map, hlτ, Nat.le_refl]
  have hτs : τs.map (BC.Value.subst σ.shift) = τs.map (BC.Value.subst σ) :=
    List.map_congr_left (fun τ hτ => subst_shift_of_LC (fun a ha =>
      hσ a (wellFormed_typeVars (hτw τ hτ) a ha)))
  have hone : ∀ τ : BC.Value, τ.WellFormed D f_d.tyVarCtx →
      (τ.substDecl f_d.binders (ℓs.map some) τs).subst σ.shift =
        τ.substDecl f_d.binders (ℓs.map (some ∘ BC.LftVar.rename σ.lft))
          (τs.map (BC.Value.subst σ)) := by
    intro τ hτ
    have hscope : τ.typeVars ⊆ f_d.binders.boundTypeVars := by
      intro a ha
      have hmem := wellFormed_typeVars hτ a ha
      simpa [BC.FunDecl.tyVarCtx, BC.TypeDecl.boundTypeVars, BC.FunDecl.binders,
        Function.comp_def] using hmem
    rw [substDecl_subst hlen hscope, hτs, List.map_map]
    simp only [Function.comp_def, Option.map_some]
    rfl
  rw [hf.fnSig_eq, hf.fnSig_eq]
  simp only [BC.FunDecl.sig, BC.Value.subst, List.map_map]
  congr 1
  · rw [BC.FunDecl.boundConstraints_rename, List.map_map]
    rfl
  · refine List.map_congr_left (fun p hp => ?_)
    exact hone _ (hwdecl _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨p, List.mem_append_left _ hp, rfl⟩)))
  · exact hone _ (hwdecl _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- A type compatible with a well-formed type, whose lifetimes are valid, is
    well formed outside the layout annotations: validity is arity-aware, so it
    gives local closedness outside layout positions. -/
theorem wellFormed_of_compat_valid {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Value} (hD : D.WellFormed) (hc : BC.Compat D τ τ')
    (hw : τ'.WellFormedV D Δ) (hv : τ.AllValidLifetimes Γ) : τ.WellFormedV D Δ :=
  BC.Value.WellFormedV.of_valid hv ((hc.wellFormedRec_iff hD).mpr hw.2)

theorem evalRv_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hvalid : ∀ υ : BC.Value, υ.AllValidLifetimes Ξ → (υ.subst σ).AllValidLifetimes Γ)
    (hallLive : ∀ υ : BC.Value, υ.AllLiveLifetimes Ξ → (υ.subst σ).AllLiveLifetimes Γ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy Δ_d υ υ' → BC.Copy Δ (υ.subst σ) (υ'.subst σ))
    (hshared : ∀ υ υ' : BC.Value, υ.ArityOk D → υ'.ArityOk D →
      BC.SharedSubtype D Δ_d Ξ υ υ' → BC.SharedSubtype D Δ Γ (υ.subst σ) (υ'.subst σ))
    (hforget : ∀ (a : BC.Value) inside, a.WellFormed D Δ_d →
      BC.Forgettable D Δ_d Ξ ∅ inside a → BC.Forgettable D Δ Γ ∅ inside (a.subst σ))
    (hcallable : ∀ a : BC.Value, a.WellFormed D Δ_d → a.Callable D Δ_d Ξ →
      (a.subst σ).Callable D Δ Γ)
    (h : BC.EvalRv D Δ_d Ξ Ω rv τ Ω') (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_d) :
    BC.EvalRv D Δ Γ (substEnv σ Ω) (rv.subst σ) (τ.subst σ) (substEnv σ Ω') ∧
      τ.WellFormedV D Δ_d ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_d := by
  have hL : σ.lft = σ.applyLft := by rfl
  cases h with
  | op he hop =>
      subst he
      obtain ⟨hop', hτ, hout⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      refine ⟨?_, hτ, hout⟩
      simp only [BC.Rvalue.subst]
      exact .op rfl hop'
  | mutBorrow he ha hc hvalidP hb hge hwrite hτ =>
      subst he; subst hτ
      obtain ⟨α', hα', -⟩ := BC.LftLe.live_right hge _ rfl hb
      obtain rfl := Option.some.inj hα'
      have hwc := envAccess_wellFormed hw ha
      have hwp := wellFormed_of_compat_valid hD hc hwc hvalidP
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨?_, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.mutLoan rfl hc) ⟨BC.LftVar.LC_free _ _, hwp.1⟩⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        refine .mutBorrow rfl ha' (compat_subst hD hwp.arityOk hc)
          (hvalid _ hvalidP) (hlive _ hb) (hm.le hge) ?_ rfl
        simpa only [BC.Value.subst, Option.map_some, hL, BC.LftVar.rename] using
          envWrite_subst (σ := σ) hwrite
      · exact BC.Value.WellFormedV.mutBorrow_iff.mpr ⟨hc, hwp, hwc, BC.LftVar.LC_free _ _⟩
  | resBorrow he hτ ha hα hβ hge hpc hpf hpLive hfLive hwrite =>
      subst he; subst hτ
      have hwc := envAccess_wellFormed hw ha
      have hwp := wellFormed_of_compat_valid hD hpc hwc hpLive
      have hwf' := wellFormed_of_compat_valid hD hpf.symm hwp hfLive
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨?_, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.resLoan rfl hpc (hpc.symm.trans hpf) (.refl rfl))
        ⟨BC.LftVar.LC_free _ _, hwp.1, hwc.1, BC.LftVar.LC_free _ _, hwf'.1⟩⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        refine .resBorrow rfl rfl ha' (hlive _ hα) (hlive _ hβ) (hm.le hge)
          (compat_subst hD hwp.arityOk hpc) (compat_subst hD hwp.arityOk hpf)
          (hvalid _ hpLive) (hvalid _ hfLive) ?_
        simpa only [BC.Value.subst, Option.map_some, hL, BC.LftVar.rename] using
          envWrite_subst (σ := σ) hwrite
      · exact BC.Value.WellFormedV.resBorrow_iff.mpr
          ⟨hpf, hwp, hwf', BC.LftVar.LC_free _ _, BC.LftVar.LC_free _ _⟩
  | shrBorrowFresh he ha hb hge hss hvalidC hwrite hτ =>
      subst he; subst hτ
      obtain ⟨α', hα', -⟩ := BC.LftLe.live_right hge _ rfl hb
      obtain rfl := Option.some.inj hα'
      have hwa := envAccess_wellFormed hw ha
      have hc := hss.toCompatRec hD hwa.2
      have hwc := wellFormed_of_compat_valid hD hc.symm hwa hvalidC
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨?_, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.shrLoan rfl (.refl rfl)) ⟨BC.LftVar.LC_free _ _, hwa.1⟩⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        refine .shrBorrowFresh rfl ha' (hlive _ hb) (hm.le hge)
          (hshared _ _ hwa.arityOk hwc.arityOk hss) (hvalid _ hvalidC) ?_ rfl
        simpa only [BC.Value.subst, Option.map_some, hL, BC.LftVar.rename] using
          envWrite_subst (σ := σ) hwrite
      · exact BC.Value.WellFormedV.shrBorrow_iff.mpr ⟨hwc, BC.LftVar.LC_free _ _⟩
  | shrBorrowBorrow he ha hb hge hproj hss hvalidC hτ hout =>
      subst he; subst hτ; subst hout
      obtain ⟨α', hα', -⟩ := BC.LftLe.live_right hge _ rfl hb
      obtain rfl := Option.some.inj hα'
      have hwl := envAccess_wellFormed hw ha
      have hwa := read_wellFormed (access_read hproj)
        (BC.Value.WellFormedV.shrBorrow_iff.mp hwl).1
      have hwc := wellFormed_of_compat_valid hD (hss.toCompatRec hD hwa.2).symm hwa hvalidC
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa, BC.Value.subst, Option.map_some, hL] at ha'
      have hp' := access_subst hm hlive hproj
      simp only [substCapa] at hp'
      refine ⟨?_, ?_, hw⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        exact .shrBorrowBorrow rfl ha' (hlive _ hb) (hm.le hge) hp'
          (hshared _ _ hwa.arityOk hwc.arityOk hss) (hvalid _ hvalidC) rfl rfl
      · exact BC.Value.WellFormedV.shrBorrow_iff.mpr ⟨hwc, BC.LftVar.LC_free _ _⟩
  | shrBorrowLoan he ha hb hge hproj hss hvalidC hτ hout =>
      subst he; subst hτ; subst hout
      have hwl := envAccess_wellFormed hw ha
      have hwa := read_wellFormed (access_read hproj)
        (BC.Value.WellFormedV.shrLoan_iff.mp hwl).1
      have hwc := wellFormed_of_compat_valid hD (hss.toCompatRec hD hwa.2).symm hwa hvalidC
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa, BC.Value.subst, Option.map_some, hL] at ha'
      have hp' := access_subst hm hlive hproj
      simp only [substCapa] at hp'
      refine ⟨?_, ?_, hw⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        exact .shrBorrowLoan rfl ha' (hlive _ hb) (hm.le hge) hp'
          (hshared _ _ hwa.arityOk hwc.arityOk hss) (hvalid _ hvalidC) rfl rfl
      · exact BC.Value.WellFormedV.shrBorrow_iff.mpr ⟨hwc, BC.LftVar.LC_free _ _⟩
  | boolNeg he hop hτ =>
      subst he; subst hτ
      obtain ⟨hop', hτ, hout⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      refine ⟨?_, hτ, hout⟩
      simp only [BC.Rvalue.subst, BC.Value.subst]
      exact .boolNeg rfl (by simpa only [BC.Value.subst] using hop') rfl
  | u32Add he hop₀ hop₁ hτ =>
      subst he; subst hτ
      obtain ⟨hop₀', hτ₀, hw₀⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₀ hw
      obtain ⟨hop₁', hτ₁, hw₁⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₁ hw₀
      refine ⟨?_, hτ₁, hw₁⟩
      simp only [BC.Rvalue.subst, BC.Value.subst]
      exact .u32Add rfl (by simpa only [BC.Value.subst] using hop₀')
        (by simpa only [BC.Value.subst] using hop₁') rfl
  | new he hop hτ =>
      subst he; subst hτ
      obtain ⟨hop', hτ, hout⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      refine ⟨?_, ?_, hout⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst]
        exact .new rfl hop' rfl
      · exact BC.Value.WellFormedV.box_iff.mpr hτ
  | @fnPtr f f_d n ℓs τs s τ_fn he hf hlℓ hlτ hs hsig hℓs hτv hτw hcons hmv hfg hcl
      hcallsig hτ hΩ =>
      subst he; subst hτ; subst hΩ; subst hsig; subst hs
      have hσ : ∀ a ∈ Δ_d.names, (σ.ty a).LC [] := fun a ha => by
        simpa only [BC.Value.subst] using
          (hwf (.var a) ⟨trivial, BC.Value.WellFormedRec.var_iff.mpr ha⟩).toLC
      have hℓLC : ∀ ℓ ∈ ℓs.map some, BC.LftVar.LC [n] ℓ := by
        intro ℓ hℓ
        obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ
        rcases hℓs ℓ₀ hℓ₀ with ⟨α, rfl, -⟩ | ⟨m, hm, rfl⟩
        · trivial
        · exact hm
      have hsigWF : (D.fnSig f n (ℓs.map some) τs).type.WellFormed D Δ_d := by
        rw [hf.fnSig_eq]
        exact BC.FunDecl.sig_wellFormed hD hf hℓLC hlτ hτw
      have hsigEq := sig_subst hD hf n ℓs hlτ hτw hσ
      have hmapFree : ∀ x : Option BC.LftVar,
          BC.LftVar.mapFree (Option.map σ.applyLft) x = x.map (BC.LftVar.rename σ.lft) := by
        rintro (_ | (a | b))
        · rfl
        · rfl
        · rfl
      have hbound : ∀ x : Option BC.LftVar,
          BC.LftVar.isBound (x.map (BC.LftVar.rename σ.lft)) = BC.LftVar.isBound x := by
        rintro (_ | (a | b))
        · rfl
        · rfl
        · rfl
      refine ⟨?_, hsigWF.toV, hw⟩
      simp only [BC.Rvalue.subst]
      refine .fnPtr rfl hf (by simpa using hlℓ) (by simpa using hlτ) rfl hsigEq
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hsigEq ▸ hcallable _ hsigWF hcallsig) rfl rfl
      · intro ℓ hℓ
        obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ
        rcases hℓs ℓ₀ hℓ₀ with ⟨α, rfl, hα⟩ | ⟨m, hm, rfl⟩
        · exact .inl ⟨σ.lft α, rfl, hlive α hα⟩
        · exact .inr ⟨m, hm, rfl⟩
      · intro τ hτ
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hτ
        exact hallLive υ (hτv υ hυ)
      · intro τ hτ
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hτ
        exact hwf υ (hτw υ hυ)
      · rw [hf.fnSig_eq] at hcons ⊢
        rw [BC.FunDecl.satisfies_sig_iff] at hcons ⊢
        intro c hc hb
        have hmap : (ℓs.map (BC.LftVar.rename σ.lft)).map some =
            (ℓs.map some).map (Option.map (BC.LftVar.rename σ.lft)) := by
          simp only [List.map_map, Function.comp_def, Option.map_some]
        rw [hmap, ← BC.TypeDecl.lftArg_map rfl, ← BC.TypeDecl.lftArg_map rfl] at hb ⊢
        rw [hbound, hbound] at hb
        have hle := hm.le (hcons c hc hb)
        rwa [hmapFree, hmapFree] at hle
      · intro j τ hj hmj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hmove υ (hmv j υ hυ hmj)
      · intro j τ hj hfj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hforget υ false (hτw υ (List.mem_of_getElem? hυ)) (hfg j υ hυ hfj)
      · intro j τ hj hcj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hcallable υ (hτw υ (List.mem_of_getElem? hυ)) (hcl j υ hυ hcj)

end BorrowCheck.LLBCA.Call

end
