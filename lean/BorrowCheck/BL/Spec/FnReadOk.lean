module

public import BorrowCheck.BL.Spec.FnRealize
public import BorrowCheck.BL.Spec.FnGamma
public import BorrowCheck.BL.Spec.FnInst
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.Equivariance

@[expose] public section

set_option linter.unusedSectionVars false

/-! Readings of the type variables that satisfy BC's clauses for their bounds (`ReadingOk`), renamed apart and
    packed into one substitution read by one naming, with the union of their contexts. -/

namespace BorrowCheck.BC

theorem Ty.Moveable.substTy {D : DeclCtx} {Δ Δ' : TyVarCtx} {T_d : TypeDecl} {θs : List Ty}
    (hv : ∀ a ∈ Δ.names, TyVarMove Δ a → ((T_d.tyArg θs a).getD (.var a)).Moveable D Δ') :
    ∀ {τ : Ty}, τ.Moveable D Δ → τ.WellFormed D Δ → (τ.substTy T_d θs).Moveable D Δ' := by
  intro τ h
  induction h with
  | lit e => intro _; subst e; simp only [Ty.substTy]; exact .lit rfl
  | var e hm => intro hw; subst e; simp only [Ty.substTy]; exact hv _ (Ty.WellFormed.var_iff.1 hw) hm
  | mutBorrow e => intro _; subst e; simp only [Ty.substTy]; exact .mutBorrow rfl
  | shrBorrow e => intro _; subst e; simp only [Ty.substTy]; exact .shrBorrow rfl
  | resBorrow e => intro _; subst e; simp only [Ty.substTy]; exact .resBorrow rfl
  | box e => intro _; subst e; simp only [Ty.substTy]; exact .box rfl
  | bot e => intro _; subst e; simp only [Ty.substTy]; exact .bot rfl
  | fnPtr e => intro _; subst e; simp only [Ty.substTy]; exact .fnPtr rfl
  | symbolic e => intro _; subst e; simp only [Ty.substTy]; exact .symbolic rfl
  | tuple e _ ih =>
    intro hw; subst e; simp only [Ty.WellFormed.tuple_iff] at hw; simp only [Ty.substTy]
    exact .tuple rfl fun i hi => by
      simp only [List.getElem_map]
      exact ih i (by simpa using hi) (hw _ (List.getElem_mem _))
  | adt e hT hC hl _ ih =>
    intro hw; subst e
    obtain ⟨-, hτs, -⟩ := Ty.WellFormed.adt_iff.1 hw
    simp only [Ty.substTy]
    exact .adt rfl hT hC (by simpa using hl) fun j hj hc => by
      simp only [List.getElem_map]
      exact ih j (by simpa using hj) hc (hτs _ (List.getElem_mem _))
  | cons e _ ih =>
    intro hw; subst e
    obtain ⟨-, -, hυs⟩ := Ty.WellFormed.cons_iff.1 hw
    simp only [Ty.substTy]
    exact .cons rfl fun k hk => by
      simp only [List.getElem_map]
      exact ih k (by simpa using hk) (hυs _ (List.getElem_mem _))
  | mutLoan e h0 _ ih =>
    intro hw; subst e; simp only [Ty.WellFormed.mutLoan_iff] at hw; simp only [Ty.substTy]
    exact .mutLoan rfl h0 (ih hw.1)
  | shrLoan e h0 _ ih =>
    intro hw; subst e; simp only [Ty.WellFormed.shrLoan_iff] at hw; simp only [Ty.substTy]
    exact .shrLoan rfl h0 (ih hw.1)
  | resLoan e h0 h1 _ ih =>
    intro hw; subst e; simp only [Ty.WellFormed.resLoan_iff] at hw; simp only [Ty.substTy]
    exact .resLoan rfl h0 h1 (ih hw.2.2.2.2.1)
  | ifThenElse e _ _ ih₀ ih₁ =>
    intro hw; subst e; simp only [Ty.WellFormed.ifThenElse_iff] at hw; simp only [Ty.substTy]
    exact .ifThenElse rfl (ih₀ hw.2.1) (ih₁ hw.2.2)
  | @variants _ _ _ V e _ ih =>
    intro hw; subst e
    have hwV : ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases hw with
      | variants hv _ _ _ _ _ _ _ h => cases hv; exact h
      | _ => cases ‹_›
    rw [Ty.substTy_variants]
    refine .variants rfl fun n υs' hn' k hk' => ?_
    obtain ⟨υs, hn, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn'
    have hk : k < υs.length := by simpa using hk'
    simp only [List.getElem_map]
    exact ih n υs hn k hk (hwV n υs hn k hk)

theorem Copyable.substTy {D : DeclCtx} {Δ Δ' : TyVarCtx} {T_d : TypeDecl} {θs : List Ty}
    (hv : ∀ a ∈ Δ.names, TyVarCopy Δ a → Copyable D Δ' ((T_d.tyArg θs a).getD (.var a))) :
    ∀ {τ : Ty}, Copyable D Δ τ → τ.WellFormed D Δ → Copyable D Δ' (τ.substTy T_d θs) := by
  intro τ h
  induction h with
  | lit e => intro _; subst e; simp only [Ty.substTy]; exact .lit rfl
  | var e hc => intro hw; subst e; simp only [Ty.substTy]; exact hv _ (Ty.WellFormed.var_iff.1 hw) hc
  | shrBorrow e => intro _; subst e; simp only [Ty.substTy]; exact .shrBorrow rfl
  | shrLoan e _ ih =>
    intro hw; subst e; simp only [Ty.WellFormed.shrLoan_iff] at hw; simp only [Ty.substTy]
    exact .shrLoan rfl (ih hw.1)
  | tuple e _ ih =>
    intro hw; subst e; simp only [Ty.WellFormed.tuple_iff] at hw; simp only [Ty.substTy]
    exact .tuple rfl fun i hi => by
      simp only [List.getElem_map]
      exact ih i (by simpa using hi) (hw _ (List.getElem_mem _))
  | symbolic e => intro _; subst e; simp only [Ty.substTy]; exact .symbolic rfl
  | ifThenElse e _ _ ih₀ ih₁ =>
    intro hw; subst e; simp only [Ty.WellFormed.ifThenElse_iff] at hw; simp only [Ty.substTy]
    exact .ifThenElse rfl (ih₀ hw.2.1) (ih₁ hw.2.2)
  | fnPtr e => intro _; subst e; simp only [Ty.substTy]; exact .fnPtr rfl
  | adt e hT hC hl _ ih =>
    intro hw; subst e
    obtain ⟨-, hτs, -⟩ := Ty.WellFormed.adt_iff.1 hw
    simp only [Ty.substTy]
    exact .adt rfl hT hC (by simpa using hl) fun j hj hc => by
      simp only [List.getElem_map]
      exact ih j (by simpa using hj) hc (hτs _ (List.getElem_mem _))
  | cons e _ ih =>
    intro hw; subst e
    obtain ⟨-, -, hυs⟩ := Ty.WellFormed.cons_iff.1 hw
    simp only [Ty.substTy]
    exact .cons rfl fun k hk => by
      simp only [List.getElem_map]
      exact ih k (by simpa using hk) (hυs _ (List.getElem_mem _))
  | @variants _ _ _ V e _ ih =>
    intro hw; subst e
    have hwV : ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases hw with
      | variants hv _ _ _ _ _ _ _ h => cases hv; exact h
      | _ => cases ‹_›
    rw [Ty.substTy_variants]
    refine .variants rfl fun n υs' hn' k hk' => ?_
    obtain ⟨υs, hn, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn'
    have hk : k < υs.length := by simpa using hk'
    simp only [List.getElem_map]
    exact ih n υs hn k hk (hwV n υs hn k hk)

theorem instDecl_tyArg_map (ns : List Lifetime) (vs : List String) (θ : String → Ty) {a : String} (ha : a ∈ vs) :
    (instDecl ns vs).tyArg (vs.map θ) a = some (θ a) := by
  unfold TypeDecl.tyArg
  split
  · rename_i j hj
    obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
    simp only [instDecl, List.length_map] at hlt
    simp only [instDecl, List.getElem_map, decide_eq_true_eq] at hp
    simp [List.getElem?_map, List.getElem?_eq_getElem hlt, hp]
  · rename_i hn
    exfalso
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := List.findIdx?_eq_none_iff.1 hn ⟨vs[i], .covariant⟩
      (by simp only [instDecl]; exact List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
    simp at this

/-- The synthetic declaration's lifetimes are the identity from `Γ` into a weakening of it except on `Z`, `Z` apart
    from the names. -/
theorem instDecl_lftSubstOk_except {Γ Γ' : LftCtx} {Z : Finset Lifetime} (h : Ctx.LeExcept Z Γ Γ')
    {ns : List Lifetime} {vs : List String} (hns : ∀ x ∈ Γ.live, x ∈ ns) (hZ : ∀ x ∈ ns, x ∉ Z) :
    LftSubstOk (instDecl ns vs) (ns.map some) Γ Γ' := by
  have hav : ∀ α : Option Lifetime, LftAvoids Z (α.bind ((instDecl ns vs).lftArg (ns.map some))) := fun α z hz e => by
    rcases α with _ | x
    · cases e
    · simp only [Option.bind_some, instDecl_lftArg] at e
      split_ifs at e with hx
      · cases e; exact hZ _ hx hz
  obtain ⟨h₁, h₂⟩ := instDecl_lftSubstOk (vs := vs) hns
  exact ⟨fun hl => h.lftLe (h₁ hl) (hav _), fun hd => h.lftDead (h₂ hd) (hav _)⟩

theorem LftVar.optClose_self {γs : List Lifetime} {k : Nat} {α : Option LftVar}
    (h : ∀ x ∈ LftVar.freeLifetimes α, x ∉ γs) : α.map (LftVar.close γs k) = α := by
  rcases α with _ | (x | b)
  · rfl
  · have hx : x ∉ γs := h x (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    simp [LftVar.close, List.idxOf?_eq_none_iff.2 hx]
  · rfl

theorem Ty.close_self {γs : List Lifetime} :
    ∀ (τ : Ty) (k : Nat), (∀ x ∈ τ.fullLifetimes, x ∉ γs) → τ.close γs k = τ := by
  refine Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _ _ _; simp [Ty.close]
  case var => intro _ _ _; simp [Ty.close]
  case symbolic => intro _ _ _ _; simp [Ty.close]
  case mutBorrow =>
    intro α p c ihp ihc k h
    simp only [Ty.fullLifetimes, Finset.mem_union] at h
    simp only [Ty.close, LftVar.optClose_self fun x hx => h x (.inl (.inl hx)),
      ihp k fun x hx => h x (.inl (.inr hx)), ihc k fun x hx => h x (.inr hx)]
  case shrBorrow =>
    intro α τ ih k h
    simp only [Ty.fullLifetimes, Finset.mem_union] at h
    simp only [Ty.close, LftVar.optClose_self fun x hx => h x (.inl hx), ih k fun x hx => h x (.inr hx)]
  case mutLoan =>
    intro α τ ih k h
    simp only [Ty.fullLifetimes, Finset.mem_union] at h
    simp only [Ty.close, LftVar.optClose_self fun x hx => h x (.inl hx), ih k fun x hx => h x (.inr hx)]
  case shrLoan =>
    intro α τ ih k h
    simp only [Ty.fullLifetimes, Finset.mem_union] at h
    simp only [Ty.close, LftVar.optClose_self fun x hx => h x (.inl hx), ih k fun x hx => h x (.inr hx)]
  case resBorrow =>
    intro α p β f ihp ihf k h
    simp only [Ty.fullLifetimes, Finset.mem_union] at h
    simp only [Ty.close, LftVar.optClose_self fun x hx => h x (.inl (.inl (.inl hx))),
      LftVar.optClose_self fun x hx => h x (.inl (.inr hx)), ihp k fun x hx => h x (.inl (.inl (.inr hx))),
      ihf k fun x hx => h x (.inr hx)]
  case resLoan =>
    intro α p c β f ihp ihc ihf k h
    simp only [Ty.fullLifetimes, Finset.mem_union] at h
    simp only [Ty.close, LftVar.optClose_self fun x hx => h x (.inl (.inl (.inl (.inl hx)))),
      LftVar.optClose_self fun x hx => h x (.inl (.inr hx)), ihp k fun x hx => h x (.inl (.inl (.inl (.inr hx)))),
      ihc k fun x hx => h x (.inl (.inl (.inr hx))), ihf k fun x hx => h x (.inr hx)]
  case box =>
    intro τ ih k h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.close, ih k h]
  case bot =>
    intro τ ih k h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.close, ih k h]
  case tuple =>
    intro vs ih k h
    simp only [Ty.fullLifetimes] at h
    simp only [Ty.close]
    congr 1
    conv_rhs => rw [← List.map_id vs]
    exact List.map_congr_left fun v hv => ih v hv k fun x hx => h x (Tys.mem_foldl_union_iff.2 (.inr ⟨v, hv, hx⟩))
  case adt =>
    intro U βs vs ih k h
    simp only [Ty.fullLifetimes, Finset.mem_union] at h
    simp only [Ty.close]
    congr 1
    · conv_rhs => rw [← List.map_id βs]
      refine List.map_congr_left fun α hα => LftVar.optClose_self fun x hx => h x (.inl ?_)
      rcases α with _ | (y | b) <;> simp_all [LftVar.freeLifetimes, LftVar.toFree?]
      exact ⟨_, hα, by simp [LftVar.toFree?]⟩
    · conv_rhs => rw [← List.map_id vs]
      exact List.map_congr_left fun v hv => ih v hv k fun x hx =>
        h x (.inr (Tys.mem_foldl_union_iff.2 (.inr ⟨v, hv, hx⟩)))
  case cons =>
    intro U n vs us ihv ihu k h
    simp only [Ty.fullLifetimes, Finset.mem_union] at h
    simp only [Ty.close]
    congr 1
    · conv_rhs => rw [← List.map_id vs]
      exact List.map_congr_left fun v hv => ihv v hv k fun x hx =>
        h x (.inl (Tys.mem_foldl_union_iff.2 (.inr ⟨v, hv, hx⟩)))
    · conv_rhs => rw [← List.map_id us]
      exact List.map_congr_left fun v hv => ihu v hv k fun x hx =>
        h x (.inr (Tys.mem_foldl_union_iff.2 (.inr ⟨v, hv, hx⟩)))
  case fnPtr =>
    intro n C vs τ ihs ih k h
    simp only [Ty.fullLifetimes, Finset.mem_union] at h
    simp only [Ty.close]
    congr 1
    · unfold LftVarConstraint.close
      conv_rhs => rw [← List.map_id C]
      refine List.map_congr_left fun c hc => ?_
      have hc' : ∀ x, x ∈ LftVar.freeLifetimes c.shorter ∨ x ∈ LftVar.freeLifetimes c.longer →
          x ∈ LftVarConstraint.lifetimes C := fun x hx => by
        unfold LftVarConstraint.lifetimes
        clear ihs ih h
        induction C using List.reverseRecOn with
        | nil => simp at hc
        | append_singleton C d ihC =>
          rw [List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, Finset.mem_union]
          rcases List.mem_append.1 hc with hc | hc
          · exact .inl (.inl (ihC hc))
          · simp at hc; subst hc; tauto
      rw [LftVar.optClose_self fun x hx => h x (.inl (.inl (hc' x (.inl hx)))),
        LftVar.optClose_self fun x hx => h x (.inl (.inl (hc' x (.inr hx))))]
      rfl
    · conv_rhs => rw [← List.map_id vs]
      exact List.map_congr_left fun v hv => ihs v hv (k + 1) fun x hx =>
        h x (.inl (.inr (Tys.mem_foldl_union_iff.2 (.inr ⟨v, hv, hx⟩))))
    · exact ih (k + 1) fun x hx => h x (.inr hx)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k h
    simp only [Ty.fullLifetimes, Finset.mem_union] at h
    simp only [Ty.close, ih₀ k fun x hx => h x (.inl hx), ih₁ k fun x hx => h x (.inr hx)]
  case variants =>
    intro U τs V ihτ ihV k h
    rw [Ty.close_variants]
    congr 1
    · conv_rhs => rw [← List.map_id τs]
      exact List.map_congr_left fun v hv => ihτ v hv k fun x hx =>
        h x (Ty.mem_fullLifetimes_variants.mpr (.inl (Tys.mem_foldl_union_iff.2 (.inr ⟨v, hv, hx⟩))))
    · exact Variants.map_optMap_id fun υs hυs => by
        conv_rhs => rw [← List.map_id υs]
        exact List.map_congr_left fun υ hυ => ihV υs hυs υ hυ k fun x hx =>
          h x (Ty.mem_fullLifetimes_variants.mpr (.inr ⟨υs, hυs, υ, hυ, hx⟩))

theorem TypeDecl.tyArg_mem_of {T_d : TypeDecl} {τs : List Ty} {a : String} {v : Ty} (h : T_d.tyArg τs a = some v) :
    v ∈ τs := by
  unfold TypeDecl.tyArg at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

theorem Ty.substTy_close {T_d : TypeDecl} {θs : List Ty} {γs : List Lifetime}
    (hθ : ∀ v ∈ θs, ∀ k, v.close γs k = v) :
    ∀ (τ : Ty) (k : Nat), (τ.close γs k).substTy T_d θs = (τ.substTy T_d θs).close γs k := by
  refine Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _ _; simp [Ty.close, Ty.substTy]
  case symbolic => intro _ _ _; simp [Ty.close, Ty.substTy]
  case var =>
    intro a k
    simp only [Ty.close, Ty.substTy]
    cases h : T_d.tyArg θs a with
    | none => simp [Ty.close]
    | some v => exact (hθ v (TypeDecl.tyArg_mem_of h) k).symm
  case tuple =>
    intro vs ih k
    simp only [Ty.close, Ty.substTy, List.map_map, Function.comp_def]
    exact congrArg Ty.tuple (List.map_congr_left (fun v hv => ih v hv k))
  case mutBorrow => intro α p c ihp ihc k; simp only [Ty.close, Ty.substTy, ihp k, ihc k]
  case shrBorrow => intro α τ ih k; simp only [Ty.close, Ty.substTy, ih k]
  case mutLoan => intro α τ ih k; simp only [Ty.close, Ty.substTy, ih k]
  case shrLoan => intro α τ ih k; simp only [Ty.close, Ty.substTy, ih k]
  case resLoan => intro α p c β f ihp ihc ihf k; simp only [Ty.close, Ty.substTy, ihp k, ihc k, ihf k]
  case resBorrow => intro α p β f ihp ihf k; simp only [Ty.close, Ty.substTy, ihp k, ihf k]
  case box => intro τ ih k; simp only [Ty.close, Ty.substTy, ih k]
  case bot => intro τ ih k; simp only [Ty.close, Ty.substTy, ih k]
  case adt =>
    intro U βs vs ih k
    simp only [Ty.close, Ty.substTy, List.map_map, Function.comp_def]
    exact congrArg _ (List.map_congr_left (fun v hv => ih v hv k))
  case cons =>
    intro U n vs us ihv ihu k
    simp only [Ty.close, Ty.substTy, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihv v hv k), List.map_congr_left (fun v hv => ihu v hv k)]
  case fnPtr =>
    intro n C vs τ ihs ih k
    simp only [Ty.close, Ty.substTy, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihs v hv (k + 1)), ih (k + 1)]
  case ifThenElse => intro s τ₀ τ₁ ih₀ ih₁ k; simp only [Ty.close, Ty.substTy, ih₀ k, ih₁ k]
  case variants =>
    intro U τs V ihτ ihV k
    rw [Ty.close_variants, Ty.substTy_variants, Ty.substTy_variants, Ty.close_variants,
      Variants.map_optMap_map, Variants.map_optMap_map]
    refine congrArg₂ (Ty.variants U) ?_ ?_
    · simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left fun v hv => ihτ v hv k
    · exact Variants.map_optMap_congr fun υs hυs => by
        simp only [Function.comp_def]
        exact List.map_congr_left fun υ hυ => ihV υs hυs υ hυ k

/-- **The signature commutes with the instantiation of a declaration** at closed arguments whose lifetimes avoid the
    binders. -/
theorem FunDecl.sig_substTy {D : DeclCtx} (hD : D.WellFormed) {f : String} {f_d : FunDecl}
    (hf : D.HasFunDecl f f_d) {γs : List Lifetime} {κs : List (Option Lifetime)} {τs : List Ty}
    (hlτ : τs.length = f_d.typeVars.length) {T_d : TypeDecl} {θs : List Ty} (hθ : ∀ v ∈ θs, v.Closed)
    (hγ : ∀ v ∈ θs, ∀ x ∈ v.fullLifetimes, x ∉ γs) :
    (f_d.sig γs κs τs).substTy T_d θs = f_d.sig γs κs (τs.map (Ty.substTy T_d θs)) := by
  have hwf := hD.funDecl hf
  have hc : ∀ v ∈ θs, ∀ k, v.close γs k = v := fun v hv k => Ty.close_self v k (hγ v hv)
  have hlen : f_d.binders.typeVars.length ≤ τs.length := by simp [FunDecl.binders, hlτ]
  have hv : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.allTypeVars ⊆ f_d.binders.boundTypeVars := by
    intro τ hτ a ha
    have hτwf : τ.WellFormed D f_d.tyVarCtx := FunDecl.WellFormed.typesWf hwf τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
    have := BorrowCheck.BL.allTypeVars_of_wellFormed hτwf a ha
    simpa [FunDecl.tyVarCtx, TypeDecl.boundTypeVars, FunDecl.binders] using this
  rw [FunDecl.sig_eq, FunDecl.sig_eq]
  simp only [Ty.substTy, List.map_map, Function.comp_def, List.length_map]
  congr 1
  · exact List.map_congr_left fun p hp => by
      rw [Ty.substTy_close hc, Ty.substTy_substDecl hθ _ _ _ hlen
        (hv _ (List.mem_append_left _ (List.mem_map_of_mem hp)))]
  · rw [Ty.substTy_close hc, Ty.substTy_substDecl hθ _ _ _ hlen (hv _ (List.mem_append_right _ (by simp)))]

end BorrowCheck.BC

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC

/-- The union of a context and a family of contexts over a list of names. -/
def LftCtx.unionOn (Γ : LftCtx) (G : String → LftCtx) : List String → LftCtx
  | [] => Γ
  | a :: as =>
    let U := LftCtx.unionOn Γ G as
    { live := (G a).live ∪ U.live
      frozen := ∅
      constraints := (G a).constraints ∪ U.constraints
      frozenLive := Finset.empty_subset _
      liveValid := fun c hc => by
        rcases Finset.mem_union.1 hc with h | h
        · exact ⟨Finset.mem_union_left _ ((G a).liveValid c h).1, Finset.mem_union_left _ ((G a).liveValid c h).2⟩
        · exact ⟨Finset.mem_union_right _ (U.liveValid c h).1, Finset.mem_union_right _ (U.liveValid c h).2⟩ }

theorem LftCtx.mem_unionOn_live {Γ : LftCtx} {G : String → LftCtx} {x : Lifetime} :
    ∀ {Tv : List String}, x ∈ (LftCtx.unionOn Γ G Tv).live ↔ x ∈ Γ.live ∨ ∃ a ∈ Tv, x ∈ (G a).live
  | [] => by simp [LftCtx.unionOn]
  | a :: as => by
    simp only [LftCtx.unionOn, Finset.mem_union, LftCtx.mem_unionOn_live, List.mem_cons, exists_eq_or_imp]
    tauto

theorem LftCtx.mem_unionOn_constraints {Γ : LftCtx} {G : String → LftCtx} {c : LftConstraint} :
    ∀ {Tv : List String}, c ∈ (LftCtx.unionOn Γ G Tv).constraints ↔ c ∈ Γ.constraints ∨ ∃ a ∈ Tv, c ∈ (G a).constraints
  | [] => by simp [LftCtx.unionOn]
  | a :: as => by
    simp only [LftCtx.unionOn, Finset.mem_union, LftCtx.mem_unionOn_constraints, List.mem_cons, exists_eq_or_imp]
    tauto

section Union
variable {W : Type*} {A : Type} [Worlds W A]

private theorem le_unionOn {ρ ρ₀ : Option Lifetime → A} {R : String → Option Lifetime → A} {Γ : LftCtx}
    {G : String → LftCtx} {Tv : List String} {v : W} (h₀ : Models ρ₀ Γ v) (hG : ∀ a ∈ Tv, Models (R a) (G a) v)
    (hΓ : ∀ x ∈ Γ.live, ρ (some x) = ρ₀ (some x)) (hGa : ∀ a ∈ Tv, ∀ x ∈ (G a).live, ρ (some x) = R a (some x))
    (hdead : ∀ {α}, LftDead (LftCtx.unionOn Γ G Tv) α → Worlds.dead v (ρ α)) :
    ∀ {α β : Option Lifetime}, LftLe (LftCtx.unionOn Γ G Tv) α β →
      ∀ u, v ≤ u → Worlds.dead u (ρ β) = true → Worlds.dead u (ρ α) = true
  | _, _, .refl => fun _ _ h => h
  | _, _, .assum hc => by
    rcases LftCtx.mem_unionOn_constraints.1 hc with hc | ⟨g, hg, hc⟩
    · have hv := Γ.liveValid _ hc
      rw [hΓ _ hv.1, hΓ _ hv.2]; exact h₀.le (.assum hc)
    · have hv := (G g).liveValid _ hc
      rw [hGa g hg _ hv.1, hGa g hg _ hv.2]; exact (hG g hg).le (.assum hc)
  | _, _, .trans k₁ k₂ => fun u hu h =>
    le_unionOn h₀ hG hΓ hGa hdead k₁ u hu (le_unionOn h₀ hG hΓ hGa hdead k₂ u hu h)
  | _, _, .deadLe hd => fun _ hu _ => Worlds.dead_mono hu (hdead hd)

/-- **The union is modelled** by a naming that reads each context's live names as its own naming does, and every
    other name as one of the namings does. -/
theorem models_unionOn {ρ ρ₀ : Option Lifetime → A} {R : String → Option Lifetime → A} {Γ : LftCtx}
    {G : String → LftCtx} {Tv : List String} {v : W} (h₀ : Models ρ₀ Γ v) (hG : ∀ a ∈ Tv, Models (R a) (G a) v)
    (hn : ρ none = ρ₀ none) (hΓ : ∀ x ∈ Γ.live, ρ (some x) = ρ₀ (some x))
    (hGa : ∀ a ∈ Tv, ∀ x ∈ (G a).live, ρ (some x) = R a (some x))
    (hout : ∀ x, x ∉ (LftCtx.unionOn Γ G Tv).live → ρ (some x) = ρ₀ (some x) ∨ ∃ a ∈ Tv, ρ (some x) = R a (some x)) :
    Models ρ (LftCtx.unionOn Γ G Tv) v := by
  have hdead : ∀ {α}, LftDead (LftCtx.unionOn Γ G Tv) α → Worlds.dead v (ρ α) := fun {α} hα => by
    cases hα with
    | emptyDead e => subst e; rw [hn]; exact h₀.dead (.emptyDead rfl)
    | @dead x e hx =>
      subst e
      have hx' := fun h => hx (LftCtx.mem_unionOn_live.2 h)
      rcases hout x hx with e | ⟨a, ha, e⟩
      · rw [e]; exact h₀.dead (.dead rfl fun h => hx' (.inl h))
      · rw [e]; exact (hG a ha).dead (.dead rfl fun h => hx' (.inr ⟨a, ha, h⟩))
  exact ⟨le_unionOn h₀ hG hΓ hGa hdead, hdead⟩

/-- A naming read alive on a set of worlds `S`, modelling a context there. -/
def ReadsOkOn (S : W → Prop) (ρ : Option Lifetime → A) (Γ : LftCtx) : Prop :=
  ∀ v, S v → Models ρ Γ v ∧ ∀ x ∈ Γ.live, Worlds.dead v (ρ (some x)) = false

theorem FromBC.Models.perm {ρ : Option Lifetime → A} {Γ : LftCtx} {v : W} (h : Models ρ Γ v) (p : Equiv.Perm Lifetime) :
    Models (fun x => ρ (x.map p.symm)) (Γ.substLifetimes p) v := by
  refine ⟨fun {α β} hl u hu hd => ?_, fun {α} hd => ?_⟩
  · have hl' : LftLe Γ (α.map p.symm) (β.map p.symm) := by
      have e₁ : α = (α.map p.symm).map p := by rw [Option.map_map]; simp
      have e₂ : β = (β.map p.symm).map p := by rw [Option.map_map]; simp
      rw [e₁, e₂] at hl
      exact (LftLe.substLifetimes_iff p).1 hl
    exact h.le hl' u hu hd
  · have e₁ : α = (α.map p.symm).map p := by rw [Option.map_map]; simp
    rw [e₁] at hd
    exact h.dead ((LftDead.substLifetimes_iff p).1 hd)

theorem ReadsOkOn.perm {S : W → Prop} {ρ : Option Lifetime → A} {Γ : LftCtx} (h : ReadsOkOn S ρ Γ)
    (p : Equiv.Perm Lifetime) : ReadsOkOn S (fun x => ρ (x.map p.symm)) (Γ.substLifetimes p) := fun v hv =>
  ⟨(h v hv).1.perm p, fun x hx => by
    simp only [LftCtx.substLifetimes, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using (h v hv).2 y hy⟩

end Union

section Reading
open Classical
variable [Adts] {W : Type*} {A : Type} [Worlds W A] {ι : Interp A}

/-- A reading `τ` of the code of `a`, with its naming `ρ` and a context `Γa` where it satisfies BC's clauses for the
    bounds of `a`; `ρ` models `Γa` on the worlds `S`, its live names alive. -/
def ReadingOk (D : DeclCtx) (Δ : TyVarCtx) (ι : Interp A) (S : W → Prop) (a : String) (τ : Ty)
    (ρ : Option Lifetime → A) (Γa : LftCtx) : Prop :=
  CodeReading (ι.args.codeSk a) (ι.args.codeAtoms a) (ι.lft none) (ι.args.ty a) τ ρ ∧
    τ.resolveIte (fun _ _ => default) = τ ∧ none ∉ τ.slots ∧ τ.LiveLifetimes Γa ∧ ReadsOkOn S ρ Γa ∧
    (TyVarMove Δ a → τ.Moveable D .empty) ∧ (TyVarCopy Δ a → Copyable D .empty τ) ∧
    (TyVarForget Δ a → Forgettable D .empty Γa ∅ false τ)

theorem CodeReading.perm {sk : Ty} {as : List A} {a₀ : A} {s : Share A FromBC.BCLeaf Shape} {τ : Ty}
    {ρ : Option Lifetime → A} (h : CodeReading sk as a₀ s τ ρ) (p : Equiv.Perm Lifetime) :
    CodeReading sk as a₀ s (τ.substLifetimes p) (fun x => ρ (x.map p.symm)) := by
  obtain ⟨hw, hk, hs, h0, hsh, hsy⟩ := h
  refine ⟨Ty.WellFormed.substLifetimes p hw,
    by rw [Ty.substLifetimes_eq_mapOpt, Ty.resolve_mapOptLifetimes, Ty.skel_mapOptLifetimes, hk], ?_,
    by simpa using h0, ?_, by rw [Ty.substLifetimes_eq_mapOpt, Ty.symbolicIds_mapOptLifetimes, hsy]⟩
  · rw [Ty.substLifetimes_eq_mapOpt, Ty.slots_mapOptLifetimes, List.map_map, ← hs]
    exact List.map_congr_left fun x _ => by simp [Option.map_map]
  · rw [hsh, shareIn_substLifetimes_all]
    congr 1
    simp only [Interp.relabel]
    congr 1
    funext x
    show ρ x = ρ ((x.map p).map p.symm)
    rw [Option.map_map]; simp

/-- The lifetimes a reading occupies: those of the type and the live names of its context. -/
def readFoot (τ : Ty) (Γa : LftCtx) : Finset Lifetime := τ.fullLifetimes ∪ Γa.live

theorem ReadingOk.perm {D : DeclCtx} {Δ : TyVarCtx} {S : W → Prop} {a : String} {τ : Ty}
    {ρ : Option Lifetime → A} {Γa : LftCtx} (h : ReadingOk D Δ ι S a τ ρ Γa) (p : Equiv.Perm Lifetime) :
    ReadingOk D Δ ι S a (τ.substLifetimes p) (fun x => ρ (x.map p.symm)) (Γa.substLifetimes p) := by
  obtain ⟨hrd, hi, hn, hl, hok, hm, hc, hf⟩ := h
  refine ⟨hrd.perm p, by rw [Ty.substLifetimes_eq_mapOpt, Ty.resolveIte_mapOptLifetimes, hi], fun h' => hn ?_,
    Ty.LiveLifetimes.substLifetimes p τ hl, hok.perm p, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
  · rw [Ty.substLifetimes_eq_mapOpt, Ty.slots_mapOptLifetimes] at h'
    obtain ⟨x, hx, e⟩ := List.mem_map.1 h'
    cases x with
    | none => exact hx
    | some _ => simp at e
  · rw [Ty.substLifetimes_eq_mapOpt]; exact Ty.Moveable.mapOpt_slots _ τ hn (hm h')
  · rw [Ty.substLifetimes_eq_mapOpt]; exact Copyable.mapOpt (hc h') fun α _ => ⟨p α, rfl⟩
  · simpa using Forgettable.substLifetimesR (⇑p) (hf h')

/-- A reading renamed apart from a finite set. -/
theorem ReadingOk.rename {D : DeclCtx} {Δ : TyVarCtx} {S : W → Prop} {a : String} {τ : Ty}
    {ρ : Option Lifetime → A} {Γa : LftCtx} (h : ReadingOk D Δ ι S a τ ρ Γa) (X : Finset Lifetime) :
    ∃ (τ' : Ty) (ρ' : Option Lifetime → A) (Γa' : LftCtx), ReadingOk D Δ ι S a τ' ρ' Γa' ∧
      ∀ x ∈ readFoot τ' Γa', x ∉ X := by
  set βs := (readFoot τ Γa).toList
  obtain ⟨βs', hlen, hnd', hfr⟩ := Lifetime.exists_fresh_list (X ∪ readFoot τ Γa) βs.length
  obtain ⟨p, hp, -, -⟩ := Fresh.exists_perm_supp (X := ∅) (n := βs.length) (βs := βs) (βs' := βs')
    ⟨rfl, (readFoot τ Γa).nodup_toList, by simp⟩ ⟨hlen, hnd', by simp⟩
  have hmove : ∀ y ∈ readFoot τ Γa, p y ∉ X := fun y hy hX => by
    have hm : p y ∈ βs' := hp ▸ List.mem_map_of_mem (Finset.mem_toList.2 hy)
    exact hfr _ hm (Finset.mem_union_left _ hX)
  refine ⟨_, _, _, h.perm p, fun x hx => ?_⟩
  simp only [readFoot, Finset.mem_union, Ty.fullLifetimes_substLifetimes, LftCtx.substLifetimes,
    Finset.mem_image] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact hmove y (Finset.mem_union_left _ hy)
  · exact hmove y (Finset.mem_union_right _ hy)

/-- **Readings for finitely many variables, renamed apart** from `X` and from each other, read by one naming `ρ`
    that is each reading's on its footprint and `ι`'s elsewhere; the other variables are read as `bool`. -/
theorem readings_pack {D : DeclCtx} {Δ : TyVarCtx} {S : W → Prop} :
    ∀ (Tv : List String), Tv.Nodup → (∀ a ∈ Tv, ∃ τ ρ Γa, ReadingOk D Δ ι S a τ ρ Γa) → ∀ X : Finset Lifetime,
    ∃ (θ : String → Ty) (R : String → Option Lifetime → A) (G : String → LftCtx) (ρ : Option Lifetime → A),
      (∀ a ∈ Tv, ReadingOk D Δ ι S a (θ a) (R a) (G a) ∧ (∀ x ∈ readFoot (θ a) (G a), x ∉ X) ∧
        ∀ x ∈ readFoot (θ a) (G a), ρ (some x) = R a (some x)) ∧
      (∀ a ∈ Tv, ∀ b ∈ Tv, a ≠ b → ∀ x ∈ readFoot (θ a) (G a), x ∉ readFoot (θ b) (G b)) ∧
      (∀ a, a ∉ Tv → θ a = .lit .bool) ∧ ρ none = ι.lft none ∧
      ∀ x, (∀ a ∈ Tv, x ∉ readFoot (θ a) (G a)) → ρ (some x) = ι.lft (some x)
  | [], _, _, _ => ⟨fun _ => .lit .bool, fun _ => ι.lft, fun _ => LftCtx.empty, ι.lft, by simp, by simp,
      fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  | a :: Tv, hnd, hR, X => by
    obtain ⟨θ, R, G, ρ, hok, hdis, hout, h0, hel⟩ :=
      readings_pack Tv (List.nodup_cons.1 hnd).2 (fun b hb => hR b (.tail _ hb)) X
    obtain ⟨τ₀, ρ₀, Γ₀, h₀⟩ := hR a (.head _)
    obtain ⟨τ, ρa, Γa, hra, hav⟩ := h₀.rename (X ∪ Tv.toFinset.biUnion fun b => readFoot (θ b) (G b))
    have ha : a ∉ Tv := (List.nodup_cons.1 hnd).1
    have hne : ∀ b ∈ Tv, b ≠ a := fun b hb e => ha (e ▸ hb)
    have hapart : ∀ b ∈ Tv, ∀ x ∈ readFoot τ Γa, x ∉ readFoot (θ b) (G b) := fun b hb x hx hx' =>
      hav x hx (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, List.mem_toFinset.2 hb, hx'⟩))
    refine ⟨Function.update θ a τ, Function.update R a ρa, Function.update G a Γa,
      fun o => match o with
        | some x => if x ∈ readFoot τ Γa then ρa (some x) else ρ (some x)
        | none => ρ none, fun b hb => ?_, fun b hb c hc hbc x hx => ?_, fun b hb => ?_, h0, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · simp only [Function.update_self]
        exact ⟨hra, fun x hx hX => hav x hx (Finset.mem_union_left _ hX), fun x hx => by simp [hx]⟩
      · simp only [Function.update_of_ne (hne b hb)]
        obtain ⟨h₁, h₂, h₃⟩ := hok b hb
        refine ⟨h₁, h₂, fun x hx => ?_⟩
        have : x ∉ readFoot τ Γa := fun h => hapart b hb x h hx
        simp [this, h₃ x hx]
    · rcases List.mem_cons.1 hb with rfl | hb' <;> rcases List.mem_cons.1 hc with rfl | hc'
      · exact absurd rfl hbc
      · simp only [Function.update_self, Function.update_of_ne (hne c hc')] at hx ⊢
        exact hapart c hc' x hx
      · simp only [Function.update_self, Function.update_of_ne (hne b hb')] at hx ⊢
        exact fun h => hapart b hb' x h hx
      · simp only [Function.update_of_ne (hne b hb'), Function.update_of_ne (hne c hc')] at hx ⊢
        exact hdis b hb' c hc' hbc x hx
    · have hb' : b ≠ a := fun e => hb (e ▸ .head _)
      simp only [Function.update_of_ne hb']
      exact hout b fun h => hb (.tail _ h)
    · have hxa : x ∉ readFoot τ Γa := by simpa using hx a (.head _)
      simp only [hxa, if_false]
      exact hel x fun b hb => by
        have := hx b (.tail _ hb)
        simpa [Function.update_of_ne (hne b hb)] using this

theorem Ty.LiveLifetimes.mono_live {Γ Γ' : LftCtx} {τ : Ty} (h : τ.LiveLifetimes Γ)
    (hl : ∀ x ∈ Γ.live, x ∈ Γ'.live) : τ.LiveLifetimes Γ' := by
  refine Ty.allLifetimes_mono (fun α hα => ?_) τ h
  rcases α with _ | (x | b)
  · exact hα
  · exact hl x hα
  · trivial

/-- The substitution of chosen readings: the names `X` kept, the variables `vs` read by `θ`. -/
noncomputable def readSubst (X : Finset Lifetime) (vs : List String) (θ : String → Ty) : Subst :=
  (instDecl X.toList vs).substParams (X.toList.map some) (vs.map θ)

theorem readSubst_ty {X : Finset Lifetime} {vs : List String} {θ : String → Ty} {a : String} (ha : a ∈ vs) :
    (readSubst X vs θ).tyVars a = θ a := instDecl_substParams_ty _ vs θ ha

theorem readSubst_lft {X : Finset Lifetime} {vs : List String} {θ : String → Ty} {x : Lifetime} (hx : x ∈ X) :
    (readSubst X vs θ).lftVars x = some x := by
  rw [readSubst, instDecl_substParams_lft]; simp [hx]

section Inst
variable {D : DeclCtx} {Δ : TyVarCtx} {S : W → Prop} {Tv vs : List String} {X : Finset Lifetime}
  {θ : String → Ty} {R : String → Option Lifetime → A} {G : String → LftCtx} {ρ : Option Lifetime → A}

/-- What `readings_pack` gives, for the variables `Tv` among `vs`. -/
structure Packed (D : DeclCtx) (Δ : TyVarCtx) (ι : Interp A) (S : W → Prop) (Tv : List String) (X : Finset Lifetime)
    (θ : String → Ty) (R : String → Option Lifetime → A) (G : String → LftCtx) (ρ : Option Lifetime → A) : Prop where
  ok : ∀ a ∈ Tv, ReadingOk D Δ ι S a (θ a) (R a) (G a)
  apart : ∀ a ∈ Tv, ∀ x ∈ readFoot (θ a) (G a), x ∉ X
  agree : ∀ a ∈ Tv, ∀ x ∈ readFoot (θ a) (G a), ρ (some x) = R a (some x)
  dis : ∀ a ∈ Tv, ∀ b ∈ Tv, a ≠ b → ∀ x ∈ readFoot (θ a) (G a), x ∉ readFoot (θ b) (G b)
  out : ∀ a, a ∉ Tv → θ a = .lit .bool
  h0 : ρ none = ι.lft none
  else_ : ∀ x, (∀ a ∈ Tv, x ∉ readFoot (θ a) (G a)) → ρ (some x) = ι.lft (some x)

theorem Packed.exists (Tv : List String) (hnd : Tv.Nodup) (hR : ∀ a ∈ Tv, ∃ τ ρ Γa, ReadingOk D Δ ι S a τ ρ Γa)
    (X : Finset Lifetime) : ∃ θ R G ρ, Packed D Δ ι S Tv X θ R G ρ := by
  obtain ⟨θ, R, G, ρ, h₁, h₂, h₃, h₄, h₅⟩ := readings_pack Tv hnd hR X
  exact ⟨θ, R, G, ρ, fun a ha => (h₁ a ha).1, fun a ha => (h₁ a ha).2.1, fun a ha => (h₁ a ha).2.2, h₂, h₃, h₄, h₅⟩

variable (P : Packed D Δ ι S Tv X θ R G ρ)
include P

theorem Packed.wf (hDA : Adts.decls = D) (a : String) : (θ a).WellFormed D .empty := by
  by_cases ha : a ∈ Tv
  · exact hDA ▸ (P.ok a ha).1.1
  · rw [P.out a ha]; exact .lit rfl

theorem Packed.closed (a : String) : (θ a).WellFormed Adts.decls .empty := by
  by_cases ha : a ∈ Tv
  · exact (P.ok a ha).1.1
  · rw [P.out a ha]; exact .lit rfl

theorem Packed.sym (a : String) : (θ a).symbolicIds = ∅ ∧ ∀ s, (θ a).resolveIte s = θ a := by
  by_cases ha : a ∈ Tv
  · obtain ⟨⟨-, -, -, -, -, hsy⟩, hi, -⟩ := P.ok a ha
    exact ⟨hsy, fun s => by rw [← hi, Ty.resolveIte_resolveIte_any]⟩
  · rw [P.out a ha]; exact ⟨by simp [Ty.symbolicIds], fun s => by simp [Ty.resolveIte]⟩

theorem Packed.subst_sym (U : Ty) (hU : U.symbolicIds = ∅) :
    (U.subst (readSubst X vs θ)).symbolicIds = ∅ ∧ ∀ s, (U.subst (readSubst X vs θ)).resolveIte s = U.subst (readSubst X vs θ) := by
  have hall : ∀ a, ((readSubst X vs θ).tyVars a).symbolicIds = ∅ ∧
      ∀ s, ((readSubst X vs θ).tyVars a).resolveIte s = (readSubst X vs θ).tyVars a := fun a =>
    Subst.ofParams_tyVars_of (P := fun t => t.symbolicIds = ∅ ∧ ∀ s, t.resolveIte s = t)
      (fun _ => ⟨by simp [Ty.symbolicIds], fun s => by simp [Ty.resolveIte]⟩)
      (fun t ht => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht; exact P.sym b) a
  exact ⟨Ty.symbolicIds_subst_empty U _ hU fun a => (hall a).1,
    fun s => Ty.resolveIte_subst_fix s U _ hU fun a => (hall a).2 s⟩

theorem Packed.substTy (U : Ty) (hUX : ∀ x ∈ U.fullLifetimes, x ∈ X) :
    U.subst (readSubst X vs θ) = U.substTy (instDecl X.toList vs) (vs.map θ) :=
  Ty.subst_inst_eq_substTy _ vs _ (fun t ht => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht; exact (P.closed b).closed) U fun x hx => Finset.mem_toList.2 (hUX x hx)

theorem Packed.wellFormed (hD : Adts.decls.WellFormed) {U : Ty} (hU : U.WellFormed Adts.decls Δ)
    (hvs : ∀ a ∈ Δ.names, a ∈ vs) : (U.subst (readSubst X vs θ)).WellFormed Adts.decls .empty := by
  rw [readSubst, Ty.subst_substParams]
  refine Ty.WellFormed.substDecl hD (fun α hα => ?_) (by simp [instDecl]) (fun t ht => ?_)
    (Ty.WellFormed.names_mono (fun a ha => ?_) U hU)
  · simp only [List.map_map, List.mem_map, Function.comp_def] at hα
    obtain ⟨x, -, rfl⟩ := hα
    trivial
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht; exact P.closed b
  · simpa [TypeDecl.boundTyVarCtx, TypeDecl.boundTypeVars, instDecl] using hvs a ha

theorem Packed.reading (hvs : ∀ a ∈ Tv, a ∈ vs) {a : String} (ha : a ∈ Tv) :
    (readSubst X vs θ).tyVars a = θ a ∧ (θ a).allTypeVars = ∅ ∧
      CodeReading (ι.args.codeSk a) (ι.args.codeAtoms a) (ι.lft none) (ι.args.ty a) (θ a) ρ := by
  obtain ⟨⟨hw, hk, hs, h0, hsh, hsy⟩, hi, hn, -⟩ := P.ok a ha
  refine ⟨readSubst_ty (hvs a ha), Finset.eq_empty_of_forall_notMem fun b hb => by
    simpa [TyVarCtx.empty, TyVarCtx.names] using allTypeVars_of_wellFormed hw b hb,
    hw, hk, ?_, P.h0, ?_, hsy⟩
  · rw [← hs]
    refine List.map_congr_left fun x hx => ?_
    rcases x with _ | n
    · exact P.h0.trans h0.symm
    · exact P.agree a ha n (Finset.mem_union_left _ (Ty.mem_fullLifetimes_of_slot _ hx))
  · rw [hsh]
    exact (shareIn_lft_congr_all (ι := Interp.ofLft (R a)) (ρ := ρ) (P.h0.trans h0.symm)
      fun α hα => P.agree a ha α (Finset.mem_union_left _ (Ty.lifetimes_subset_fullLifetimes _ hα))).symm

theorem Packed.code (hvs : ∀ a ∈ Tv, a ∈ vs) {U : Ty} (hUv : ∀ a ∈ U.allTypeVars, a ∈ Tv)
    (hUX : ∀ x ∈ U.fullLifetimes, x ∈ X) (hUs : U.symbolicIds = ∅) :
    (((U.subst (readSubst X vs θ)).resolve fun _ _ => default).skel = (U.resolve ι.sym).skelIn ι.args.codeSk) ∧
      (U.subst (readSubst X vs θ)).slots.map ρ = (U.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms := by
  have h := inst_code (ι := ι) (σ := readSubst X vs θ) P.h0 (T := U)
    (fun x hx => ⟨readSubst_lft (hUX x hx), P.else_ x fun a ha h => P.apart a ha x h (hUX x hx)⟩)
    fun a ha => by
      obtain ⟨e, -, -, hk, hs, -⟩ := P.reading hvs (hUv a ha)
      rw [e]; exact ⟨(P.ok a (hUv a ha)).2.1, hk, hs⟩
  rwa [(P.subst_sym U hUs).2 ι.sym] at h

theorem Packed.share (hD : Adts.decls.WellFormed) (hvs : ∀ a ∈ Tv, a ∈ vs) (hΔ : ∀ a ∈ Δ.names, a ∈ vs) {U : Ty}
    (hU : U.WellFormed Adts.decls Δ) (hUv : ∀ a ∈ U.allTypeVars, a ∈ Tv) (hUX : ∀ x ∈ U.fullLifetimes, x ∈ X)
    (hUs : U.symbolicIds = ∅) : shareIn ι U = shareIn (Interp.ofLft ρ) (U.subst (readSubst X vs θ)) := by
  rw [shareIn_subst_real P.h0 hU
    (fun x hx => ⟨readSubst_lft (hUX x hx), P.else_ x fun a ha h => P.apart a ha x h (hUX x hx)⟩)
    fun a ha => by
      obtain ⟨e, hv, hrd⟩ := P.reading hvs (hUv a ha)
      rw [e]; exact ⟨hv, (P.ok a (hUv a ha)).2.1, hrd⟩]
  have hw := P.wellFormed hD hU hΔ
  exact shareIn_closed_congr rfl (Finset.eq_empty_of_forall_notMem fun b hb => by
    simpa [TyVarCtx.empty, TyVarCtx.names] using allTypeVars_of_wellFormed hw b hb) (P.subst_sym U hUs).1

theorem Packed.noneSlot {U : Ty} (hUX : ∀ x ∈ U.fullLifetimes, x ∈ X) (hn : none ∉ U.slots) :
    none ∉ (U.subst (readSubst X vs θ)).slots := by
  have e : (U.subst (readSubst X vs θ)).slots = U.atomsIn (fun x => id (x.bind (readSubst X vs θ).lftVars))
      (fun a => ((readSubst X vs θ).tyVars a).atomsIn id (fun _ => [])) := by
    rw [← Ty.atomsIn_subst, ← Ty.slots_map_eq_atomsIn, List.map_id]
  rw [e]
  intro hm
  refine Ty.atomsIn_forall (P := fun x : Option Lifetime => x ≠ none) U (fun x hx => ?_)
    (fun a _ y hy => ?_) none hm rfl
  · rcases x with _ | n
    · exact absurd hx hn
    · simp only [id, Option.bind_some]
      rw [readSubst_lft (hUX n (Ty.mem_fullLifetimes_of_slot _ hx))]; simp
  · rw [← Ty.slots_map_eq_atomsIn, List.map_id] at hy
    rintro rfl
    refine Subst.ofParams_tyVars_of (P := fun t => none ∉ t.slots) (fun _ => by simp [Ty.slots])
      (fun t ht => ?_) a hy
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
    by_cases hb : b ∈ Tv
    · exact (P.ok b hb).2.2.1
    · rw [P.out b hb]; simp [Ty.slots]

/-- The feet of the readings. -/
def feet (Tv : List String) (θ : String → Ty) (G : String → LftCtx) : Finset Lifetime :=
  Tv.toFinset.biUnion fun a => readFoot (θ a) (G a)

theorem Packed.live (hvs : ∀ a ∈ Tv, a ∈ vs) {Γ : LftCtx} (hΓ : ∀ x ∈ Γ.live, x ∈ X) {U : Ty}
    (hU : U.LiveLifetimes Γ) (hUv : ∀ a ∈ U.allTypeVars, a ∈ Tv) (hUs : U.symbolicIds = ∅) :
    (U.subst (readSubst X vs θ)).LiveLifetimes (LftCtx.unionOn Γ G Tv) := by
  have h := inst_live (σ := readSubst X vs θ) (N := Tv.flatMap fun a => (G a).live.toList) hU
    (fun x hx => readSubst_lft (hΓ x hx)) (fun a ha => ?_) ι.sym
  · rw [(P.subst_sym U hUs).2 ι.sym] at h
    refine Ty.LiveLifetimes.mono_live h fun x hx => ?_
    rw [LftCtx.addLives_live, Finset.mem_union, List.mem_toFinset, List.mem_flatMap] at hx
    rw [LftCtx.mem_unionOn_live]
    rcases hx with hx | ⟨b, hb, hx⟩
    · exact .inl hx
    · exact .inr ⟨b, hb, Finset.mem_toList.1 hx⟩
  · have ha' := hUv a ha
    rw [readSubst_ty (hvs a ha')]
    obtain ⟨-, -, hn, hl, -⟩ := P.ok a ha'
    refine ⟨hn, fun x hx => List.mem_flatMap.2 ⟨a, ha', Finset.mem_toList.2 ?_⟩⟩
    exact Ty.slots_live _ hl (some x) (Ty.slot_of_mem_lifetimes _ hx)

theorem Packed.leExcept {Γ : LftCtx} (hΓ : ∀ x ∈ Γ.live, x ∈ X) :
    Ctx.LeExcept (feet Tv θ G) Γ (LftCtx.unionOn Γ G Tv) := by
  refine ⟨fun c hc => .assum (LftCtx.mem_unionOn_constraints.2 (.inl hc)), fun x hxZ hx => .dead rfl fun h => ?_⟩
  rcases LftCtx.mem_unionOn_live.1 h with h | ⟨a, ha, h⟩
  · exact hx h
  · exact hxZ (Finset.mem_biUnion.2 ⟨a, List.mem_toFinset.2 ha, Finset.mem_union_right _ h⟩)

theorem Packed.feet_apart {x : Lifetime} (hx : x ∈ X) : x ∉ feet Tv θ G := fun h => by
  obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 h
  exact P.apart a (List.mem_toFinset.1 ha) x h hx

theorem Packed.models {S' : W → Prop} {Γ : LftCtx} (hΓ : ∀ x ∈ Γ.live, x ∈ X) (hS : ∀ v, S' v → S v)
    (hm : ReadsOkOn S' ι.lft Γ) : ReadsOkOn S' ρ (LftCtx.unionOn Γ G Tv) := fun v hv => by
  have hΓρ : ∀ x ∈ Γ.live, ρ (some x) = ι.lft (some x) := fun x hx =>
    P.else_ x fun a ha h => P.apart a ha x h (hΓ x hx)
  refine ⟨models_unionOn (hm v hv).1 (fun a ha => ((P.ok a ha).2.2.2.2.1 v (hS v hv)).1) P.h0 hΓρ
    (fun a ha x hx => P.agree a ha x (Finset.mem_union_right _ hx)) fun x _ => ?_, fun x hx => ?_⟩
  · by_cases h : ∃ a ∈ Tv, x ∈ readFoot (θ a) (G a)
    · obtain ⟨a, ha, h⟩ := h
      exact .inr ⟨a, ha, P.agree a ha x h⟩
    · push_neg at h
      exact .inl (P.else_ x h)
  · rcases LftCtx.mem_unionOn_live.1 hx with hx | ⟨a, ha, hx⟩
    · rw [hΓρ x hx]; exact (hm v hv).2 x hx
    · rw [P.agree a ha x (Finset.mem_union_right _ hx)]
      exact ((P.ok a ha).2.2.2.2.1 v (hS v hv)).2 x hx

theorem Packed.move (hDA : Adts.decls = D) (hΔ : ∀ a ∈ Δ.names, a ∈ vs) {U : Ty} (hm : U.Moveable D Δ)
    (hw : U.WellFormed D Δ) (hUX : ∀ x ∈ U.fullLifetimes, x ∈ X) :
    (U.subst (readSubst X vs θ)).Moveable D .empty := by
  rw [P.substTy U hUX]
  refine Ty.Moveable.substTy (fun a ha hma => ?_) hm hw
  rw [instDecl_tyArg_map _ vs θ (hΔ a ha), Option.getD_some]
  by_cases hT : a ∈ Tv
  · exact (P.ok a hT).2.2.2.2.2.1 hma
  · rw [P.out a hT]; exact .lit rfl

theorem Packed.copy (hDA : Adts.decls = D) (hΔ : ∀ a ∈ Δ.names, a ∈ vs) {U : Ty} (hc : Copyable D Δ U)
    (hw : U.WellFormed D Δ) (hUX : ∀ x ∈ U.fullLifetimes, x ∈ X) :
    Copyable D .empty (U.subst (readSubst X vs θ)) := by
  rw [P.substTy U hUX]
  refine Copyable.substTy (fun a ha hca => ?_) hc hw
  rw [instDecl_tyArg_map _ vs θ (hΔ a ha), Option.getD_some]
  by_cases hT : a ∈ Tv
  · exact (P.ok a hT).2.2.2.2.2.2.1 hca
  · rw [P.out a hT]; exact .lit rfl

theorem Packed.forget (hD : D.WellFormed) (hDA : Adts.decls = D) (hΔ : ∀ a ∈ Δ.names, a ∈ vs)
    {Γd Γ' : LftCtx} (hle : Ctx.LeExcept (feet Tv θ G) Γd Γ') (hΓd : ∀ x ∈ Γd.live, x ∈ X)
    (hfv : ∀ a, TyVarForget Δ a → a ∈ Δ.names)
    (hfa : ∀ a ∈ Tv, TyVarForget Δ a → Forgettable D .empty Γ' ∅ false (θ a))
    {U : Ty} (hf : Forgettable D Δ Γd ∅ false U) (hw : U.WellFormed D Δ) :
    Forgettable D .empty Γ' ∅ false (U.subst (readSubst X vs θ)) := by
  have hS : SubstOk D .empty Δ (instDecl X.toList vs) (X.toList.map some) (vs.map θ) Γd Γ' :=
    ⟨instDecl_lftSubstOk_except hle (fun x hx => Finset.mem_toList.2 (hΓd x hx))
        (fun x hx => P.feet_apart (Finset.mem_toList.1 hx)),
      fun a ha => by
        rw [instDecl_tyArg_map _ vs θ (hΔ a (hfv a ha)), Option.getD_some]
        by_cases hT : a ∈ Tv
        · exact hfa a hT ha
        · rw [P.out a hT]; exact .lit rfl,
      by simp [instDecl],
      fun v hv => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hv; exact P.wf hDA b,
      fun a ha => .inl (by simp [instDecl, TypeDecl.boundTypeVars, hΔ a ha])⟩
  have := Forgettable.substDeclCS_empty hD hf Γ' hS hw
  rwa [readSubst, Ty.subst_substParams]

theorem Packed.forget_union (hD : D.WellFormed) (hDA : Adts.decls = D) {Γ : LftCtx} (hΓ : ∀ x ∈ Γ.live, x ∈ X) {a : String}
    (ha : a ∈ Tv) (hfa : TyVarForget Δ a) : Forgettable D .empty (LftCtx.unionOn Γ G Tv) ∅ false (θ a) := by
  obtain ⟨⟨hw, -⟩, -, -, -, -, -, -, hf⟩ := P.ok a ha
  refine Forgettable.keep hD (F := readFoot (θ a) (G a)) (fun x hx => Finset.mem_union_right _ hx)
    (fun c hc => LftCtx.mem_unionOn_constraints.2 (.inr ⟨a, ha, hc⟩)) (fun x hx hxa hxu => ?_) (by simp)
    (fun x hx => Finset.mem_union_left _ (Ty.lifetimes_subset_fullLifetimes _ hx)) (hDA ▸ hw).toL
    (hDA ▸ hw).closed (hf hfa)
  rcases LftCtx.mem_unionOn_live.1 hxu with h | ⟨b, hb, h⟩
  · exact P.apart a ha x hx (hΓ x h)
  · by_cases hab : a = b
    · subst hab; exact hxa h
    · exact P.dis a ha b hb hab x hx (Finset.mem_union_right _ h)

theorem Packed.slot_subst (hvs : ∀ a ∈ Tv, a ∈ vs) {U : Ty} (hUX : ∀ x ∈ U.fullLifetimes, x ∈ X) {x : Lifetime}
    (hx : some x ∈ (U.subst (readSubst X vs θ)).slots) : some x ∈ U.slots ∨ x ∈ feet Tv θ G := by
  have e : (U.subst (readSubst X vs θ)).slots = U.atomsIn (fun x => id (x.bind (readSubst X vs θ).lftVars))
      (fun a => ((readSubst X vs θ).tyVars a).atomsIn id (fun _ => [])) := by
    rw [← Ty.atomsIn_subst, ← Ty.slots_map_eq_atomsIn, List.map_id]
  rw [e] at hx
  refine Ty.atomsIn_forall (P := fun o : Option Lifetime => ∀ y, o = some y → some y ∈ U.slots ∨ y ∈ feet Tv θ G)
    U (fun o ho y hy => ?_) (fun a _ o ho y hy => ?_) (some x) hx x rfl
  · rcases o with _ | z
    · simp at hy
    · have hz := readSubst_lft (X := X) (vs := vs) (θ := θ) (hUX z (Ty.mem_fullLifetimes_of_slot _ ho))
      simp only [id, Option.bind_some] at hy
      rw [hz] at hy
      cases hy; exact .inl ho
  · subst hy
    rw [← Ty.slots_map_eq_atomsIn, List.map_id] at ho
    refine .inr (Subst.ofParams_tyVars_of (P := fun t => some y ∈ t.slots → y ∈ feet Tv θ G)
      (fun _ h => by simp [Ty.slots] at h) (fun t ht h => ?_) a ho)
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
    by_cases hb : b ∈ Tv
    · exact Finset.mem_biUnion.2 ⟨b, List.mem_toFinset.2 hb,
        Finset.mem_union_left _ (Ty.mem_fullLifetimes_of_slot _ h)⟩
    · rw [P.out b hb] at h; simp [Ty.slots] at h

theorem Packed.shape (hD : Adts.decls.WellFormed) (hvs : ∀ a ∈ Tv, a ∈ vs) (hΔ : ∀ a ∈ Δ.names, a ∈ vs) {U : Ty}
    (hU : U.WellFormed Adts.decls Δ) (hUv : ∀ a ∈ U.allTypeVars, a ∈ Tv) (hUX : ∀ x ∈ U.fullLifetimes, x ∈ X)
    (hUs : U.symbolicIds = ∅) : (U.subst (readSubst X vs θ)).shape = ι.shapeOf U := by
  have hl := congrArg Share.layout (P.share hD hvs hΔ hU hUv hUX hUs)
  rw [layout_shareIn, layout_shareIn] at hl
  have := Layout.ofShape_injective hl
  exact (shapeSubst_var _).symm.trans this.symm

end Inst

theorem LftCtx.mem_unionOn_lifetimes {Γ : LftCtx} {G : String → LftCtx} {x : Lifetime} :
    ∀ {Tv : List String}, x ∈ (LftCtx.unionOn Γ G Tv).lifetimes → x ∈ Γ.lifetimes ∨ ∃ a ∈ Tv, x ∈ (G a).live
  | [], h => .inl h
  | a :: as, h => by
    simp only [LftCtx.lifetimes, LftCtx.unionOn, Finset.mem_union, Finset.notMem_empty, or_false] at h
    rcases h with h | h
    · exact .inr ⟨a, .head _, h⟩
    · rcases LftCtx.mem_unionOn_live.1 h with h | ⟨b, hb, h⟩
      · exact .inl (Finset.mem_union_left _ h)
      · exact .inr ⟨b, .tail _ hb, h⟩

theorem LftOptConstraint.toFree_toVar (c : LftOptConstraint) : LftVarConstraint.toFree c.toVar = c := by
  rcases c with ⟨_ | x, _ | y⟩ <;> rfl

/-- **A pointer to an item at type arguments with the variables of `Δ` is served**, at a world where `ι.lft` models
    `Γ` (its live names alive) and the readings of the variables are modelled: the reading of the pointer type is
    its signature at the readings of the arguments, in `Γ` joined with the readings' contexts. -/
theorem served_of_readings {D : DeclCtx} (hD : D.WellFormed) (hDA : Adts.decls = D) {Δ : TyVarCtx} {S : W → Prop}
    {vs : List String} (hΔ : ∀ a ∈ Δ.names, a ∈ vs) (hfv : ∀ a, TyVarForget Δ a → a ∈ Δ.names)
    (hR : ∀ a ∈ Δ.names, ∃ τ ρ Γa, ReadingOk D Δ ι S a τ ρ Γa)
    {Γ : LftCtx} {f : String} {f_d : FunDecl} {n : Nat}
    {αs : List LftVar} {τs : List Ty} {βs : List Lifetime} {C : List LftVarConstraint}
    {C_o : List LftOptConstraint} {τs' : List Ty} {τ' : Ty}
    (hf : D.HasFunDecl f f_d) (hα : αs.length = f_d.lifetimes.length)
    (hτl : τs.length = f_d.typeVars.length) (hfr : Fresh n βs (Γ.lifetimes ∪ LftVar.lifetimesOf αs ∪ Tys.lifetimes τs))
    (hsig : D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs = .fnPtr n C τs' τ')
    (hlv : ∀ i (hi : i < αs.length), LftLiveOpt (Γ.addLives βs) (LftVar.openFree (βs.map some) αs[i]))
    (hCo : LftVarConstraint.open (βs.map some) 0 C = C_o.map LftOptConstraint.toVar)
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j])
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j])
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j])
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ (Γ.extend βs C_o) ∅ false τs[j])
    (hsym : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅)
    {w : W} (hw : S w) (hm : Models ι.lft Γ w) (hal : ∀ x ∈ Γ.live, Worlds.dead w (ι.lft (some x)) = false) :
    servesBC w (.item f (τs.map ι.shapeOf)) []
      (.ty (((D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs).resolve ι.sym).skelIn ι.args.codeSk)
        (ι.shapeOf (D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs)))
      (((D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms) := by
  classical
  subst hDA
  set κs := LftVar.openFreeList (βs.map some) αs with hκs
  set τ_fn := Adts.decls.fnSig f βs κs τs with hτfn_def
  have hτfn : τ_fn = f_d.sig βs κs τs := by rw [hτfn_def]; unfold DeclCtx.fnSig; rw [hf]
  set Tv := (vs.filter fun a => decide (a ∈ Δ.names)).dedup with hTv
  have hmemTv : ∀ a, a ∈ Tv ↔ a ∈ vs ∧ a ∈ Δ.names := fun a => by simp [hTv]
  have hTvΔ : ∀ a ∈ Tv, a ∈ Δ.names := fun a ha => ((hmemTv a).1 ha).2
  have hTvs : ∀ a ∈ Tv, a ∈ vs := fun a ha => ((hmemTv a).1 ha).1
  have hvT : ∀ {U : Ty}, U.WellFormed Adts.decls Δ → ∀ a ∈ U.allTypeVars, a ∈ Tv := fun hU a ha =>
    (hmemTv a).2 ⟨hΔ a (allTypeVars_of_wellFormed hU a ha), allTypeVars_of_wellFormed hU a ha⟩
  set X := Γ.lifetimes ∪ LftVar.lifetimesOf αs ∪ Tys.fullLifetimes τs ∪ τ_fn.fullLifetimes ∪ βs.toFinset with hX
  obtain ⟨θ, R, G, ρ, P⟩ := Packed.exists (D := Adts.decls) (Δ := Δ) (ι := ι) (S := S) Tv (List.nodup_dedup _)
    (fun a ha => hR a (hTvΔ a ha)) X
  set σ := readSubst X vs θ with hσ
  set Γr := LftCtx.unionOn Γ G Tv with hΓr
  have hjX : ∀ j (hj : j < τs.length), ∀ x ∈ τs[j].fullLifetimes, x ∈ X := fun j hj x hx => by
    simp only [hX, Finset.mem_union]
    exact .inl (.inl (.inr (Tys.mem_foldl_union_iff.2 (.inr ⟨_, List.getElem_mem hj, hx⟩))))
  have hfX : ∀ x ∈ τ_fn.fullLifetimes, x ∈ X := fun x hx => by
    simp only [hX, Finset.mem_union]; exact .inl (.inr hx)
  have hβX : ∀ x ∈ βs, x ∈ X := fun x hx => by simp only [hX, Finset.mem_union]; exact .inr (List.mem_toFinset.2 hx)
  have hΓX : ∀ x ∈ Γ.live, x ∈ X := fun x hx => by
    simp only [hX, Finset.mem_union]; exact .inl (.inl (.inl (.inl (Finset.mem_union_left _ hx))))
  have hβΓ : ∀ x ∈ βs, x ∉ Γ.lifetimes ∧ x ∉ LftVar.lifetimesOf αs ∧ x ∉ Tys.lifetimes τs := fun x hx => by
    have := hfr.2.2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have hm : x ∈ βs.toFinset ∩ (Γ.lifetimes ∪ LftVar.lifetimesOf αs ∪ Tys.lifetimes τs) :=
        Finset.mem_inter.2 ⟨List.mem_toFinset.2 hx, by simp [h]⟩
      rw [this] at hm; simp at hm
  have hβfeet : ∀ x ∈ βs, x ∉ feet Tv θ G := fun x hx => P.feet_apart (hβX x hx)
  have hτw : τ_fn.WellFormed Adts.decls Δ := by
    rw [hτfn]; exact FunDecl.sig_wellFormed hD hf βs κs hτl fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ; exact hwf j hj
  have hτs : τ_fn.symbolicIds = ∅ := by
    rw [hτfn]; exact FunDecl.sig_symbolicIds_empty (hD.funDecl hf) fun τ hτ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ; exact hsym j hj
  set τv := τs.map (·.subst σ) with hτv
  have hτvl : τv.length = f_d.typeVars.length := by simp [hτv, hτl]
  have hθc : ∀ v ∈ vs.map θ, v.Closed := fun v hv => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hv; exact (P.closed b).closed
  have hθβ : ∀ v ∈ vs.map θ, ∀ x ∈ v.fullLifetimes, x ∉ βs := fun v hv x hx hxβ => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hv
    by_cases hb : b ∈ Tv
    · exact P.apart b hb x (Finset.mem_union_left _ hx) (hβX x hxβ)
    · rw [P.out b hb] at hx; simp [Ty.fullLifetimes] at hx
  have hcomm : τ_fn.subst σ = f_d.sig βs κs τv := by
    rw [P.substTy _ hfX, hτfn, FunDecl.sig_substTy hD hf hτl hθc hθβ, hτv]
    congr 1
    refine List.map_congr_left fun t ht => (P.substTy t fun x hx => ?_).symm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    exact hjX j hj x hx
  obtain ⟨τs'', τ'', hsig'⟩ : ∃ τs'' τ'', f_d.sig βs κs τv = .fnPtr n C τs'' τ'' := by
    have h₁ := hsig
    rw [hτfn, FunDecl.sig_eq] at h₁
    rw [FunDecl.sig_eq]
    simp only [Ty.fnPtr.injEq] at h₁
    obtain ⟨rfl, rfl, -, -⟩ := h₁
    exact ⟨_, _, rfl⟩
  have hvw : ∀ j (hj : j < τs.length), (τs[j].subst σ).WellFormed Adts.decls .empty := fun j hj =>
    P.wellFormed hD (hwf j hj) hΔ
  have hvwe : ∀ τ ∈ τv, τ.WellFormed Adts.decls .empty := fun τ hτ => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hτ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    exact hvw j hj
  have hfrR : Fresh n βs (Γr.lifetimes ∪ LftVar.lifetimesOf αs ∪ Tys.lifetimes τv) := by
    refine ⟨hfr.1, hfr.2.1, Finset.eq_empty_of_forall_notMem fun x hx => ?_⟩
    obtain ⟨hxβ, hx⟩ := Finset.mem_inter.1 hx
    have hxβ' := List.mem_toFinset.1 hxβ
    obtain ⟨h₁, h₂, h₃⟩ := hβΓ x hxβ'
    simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · rcases LftCtx.mem_unionOn_lifetimes hx with hx | ⟨a, ha, hx⟩
      · exact h₁ hx
      · exact hβfeet x hxβ' (Finset.mem_biUnion.2 ⟨a, List.mem_toFinset.2 ha, Finset.mem_union_right _ hx⟩)
    · exact h₂ hx
    · unfold Tys.lifetimes at hx
      obtain ⟨t, ht, hxt⟩ := (Tys.mem_foldl_union_iff.1 hx).resolve_left (by simp)
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      rcases P.slot_subst hTvs (hjX j hj) (Ty.slot_of_mem_lifetimes _ hxt) with hs | hs
      · exact h₃ (Tys.mem_foldl_union_iff.2 (.inr ⟨_, List.getElem_mem hj, Ty.mem_lifetimes_of_slot _ hs⟩))
      · exact hβfeet x hxβ' hs
  obtain ⟨σs, hIs, hsub, ts₀, t₀, hσC⟩ := isSig_of_fnPtr (Γ := Γr) hD hf hα hτvl hfrR hsig' hvwe
  have hle := P.leExcept (Γ := Γ) hΓX
  have hlvR : ∀ i (hi : i < αs.length), LftLiveOpt (Γr.addLives βs) (LftVar.openFree (βs.map some) αs[i]) := by
    intro i hi
    have h := hlv i hi
    revert h
    rcases LftVar.openFree (βs.map some) αs[i] with _ | x
    · exact id
    · intro h
      simp only [LftLiveOpt] at h ⊢
      rw [LftCtx.addLives_live] at h ⊢
      rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_union_left _ (LftCtx.mem_unionOn_live.2 (.inl h))
      · exact Finset.mem_union_right _ h
  have hCoZ : ∀ c ∈ C_o, LftAvoids (feet Tv θ G) c.shorter ∧ LftAvoids (feet Tv θ G) c.longer := by
    intro c hc
    have hc' : c ∈ LftVarConstraint.openFree (βs.map some) C := by
      rw [LftVarConstraint.openFree, hCo, List.map_map]
      exact List.mem_map.2 ⟨c, hc, LftOptConstraint.toFree_toVar c⟩
    obtain ⟨h₁, h₂⟩ := LftVarConstraint.openFree_endpoints hc'
    have hin : ∀ x, (x ∈ βs ∨ x ∈ LftVarConstraint.lifetimes C) → x ∉ feet Tv θ G := fun x hx => by
      rcases hx with hx | hx
      · exact hβfeet x hx
      · refine P.feet_apart (hfX x ?_)
        have : τ_fn = .fnPtr n C τs' τ' := hsig
        rw [this]; exact fnPtr_fullLifetimes_constraints hx
    exact ⟨fun z hz e => hin z (h₁ z e) hz, fun z hz e => hin z (h₂ z e) hz⟩
  have hleE : Ctx.LeExcept (feet Tv θ G) (Γ.extend βs C_o) (Γr.extend βs C_o) :=
    hle.extend (fun β hβ h => (hβΓ β hβ).1 (Finset.mem_union_left _ h)) hCoZ
  have hΓdX : ∀ x ∈ (Γ.extend βs C_o).live, x ∈ X := fun x hx => by
    rcases LftCtx.mem_extend_live hx with h | h
    · exact hΓX x h
    · exact hβX x h
  have hSA : SigArgs Adts.decls .empty Γr f τv σs := fun f_d' hf' j hj => by
    cases DeclCtx.HasFunDecl.unique hf hf'
    have hj' : j < τs.length := by simpa [hτv] using hj
    simp only [hτv, List.getElem_map]
    have hvj := hvT (hwf j hj')
    refine ⟨hvw j hj', (P.subst_sym _ (hsym j hj')).1, fun hmv => ⟨P.move rfl hΔ (hmove j hj' hmv) (hwf j hj')
      (hjX j hj'), P.noneSlot (hjX j hj') fun h => Ty.slots_live _ (hlive j hj') none h⟩,
      fun hcv => P.copy rfl hΔ (hcopy j hj' hcv) (hwf j hj') (hjX j hj'), fun hfo n' C' ts t e => ?_⟩
    rw [hσC] at e
    simp only [Ty.fnPtr.injEq] at e
    obtain ⟨rfl, rfl, -, -⟩ := e
    refine gclause_of_fnPtr hD hf (fun c hc => ((hD.funDecl hf).validLftCtx c hc).2) hα hfrR
      (by rw [show Adts.decls.fnSig f βs κs τv = f_d.sig βs κs τv by unfold DeclCtx.fnSig; rw [hf]]; exact hsig')
      hlvR hCo (by simp only [hτv]; exact List.mem_map_of_mem (List.getElem_mem hj')) ?_ ?_ ?_
    · exact P.live hTvs hΓX (hlive j hj') hvj (hsym j hj')
    · exact hvw j hj'
    · refine P.forget hD rfl hΔ hleE hΓdX hfv (fun a ha hfa => ?_) (hforget j hj' hfo) (hwf j hj')
      refine Forgettable.weaken_extend (P.forget_union hD rfl hΓX ha hfa) (fun β hβ => ⟨fun h => ?_, fun h => ?_,
        by simp⟩) C_o
      · rcases LftCtx.mem_unionOn_live.1 h with h | ⟨b, hb, h⟩
        · exact (hβΓ β hβ).1 (Finset.mem_union_left _ h)
        · exact hβfeet β hβ (Finset.mem_biUnion.2 ⟨b, List.mem_toFinset.2 hb, Finset.mem_union_right _ h⟩)
      · exact hβfeet β hβ (Finset.mem_biUnion.2 ⟨a, List.mem_toFinset.2 ha, Finset.mem_union_left _ h⟩)
  have hmR : Models ρ Γr w :=
    ((P.models (S' := fun v => v = w) hΓX (fun v e => e ▸ hw) fun v e => e ▸ ⟨hm, hal⟩) w rfl).1
  have hcode := P.code hTvs (hvT hτw) hfX hτs
  refine servesBC_iff.2 ⟨f, _, _, _, rfl, rfl, rfl, hD, τv, τ_fn.subst σ, ρ, ?_, P.wellFormed hD hτw hΔ,
    ⟨(P.subst_sym _ hτs).2 _, hcode.1, P.shape hD hTvs hΔ hτw (hvT hτw) hfX hτs⟩, ?_,
    ⟨σs, Γr, hIs, hmR, hSA, ?_⟩⟩
  · rw [hτv, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    exact P.shape hD hTvs hΔ (hwf j hj) (hvT (hwf j hj)) (hjX j hj) (hsym j hj)
  · rw [hcode.2]; exact AtomsEq.refl _ _
  · rw [hcomm, hsig']; exact hsub

theorem ofParams_shape {shp : String → Shape} {ls : List Lifetime} {vs : List String} {αs αs' : List (Option Lifetime)}
    {τs τp : List Ty} (hl : τs.length = vs.length) (hτ : τp.map Ty.shape = τs.map fun t => shapeSubst shp t.shape)
    {a : String} (ha : a ∈ vs) :
    shapeSubst shp ((Subst.ofParams ls vs αs τs).tyVars a).shape = ((Subst.ofParams ls vs αs' τp).tyVars a).shape := by
  have hl' : τp.length = vs.length := by
    have := congrArg List.length hτ; simp only [List.length_map] at this; omega
  simp only [Subst.ofParams]
  split
  · rename_i j hj
    have hjl : j < vs.length := (List.findIdx?_eq_some_iff_getElem.1 hj).1
    have := congrArg (·[j]?) hτ
    simp only [List.getElem?_map, List.getElem?_eq_getElem (hl ▸ hjl), List.getElem?_eq_getElem (hl' ▸ hjl),
      Option.map_some, Option.some.injEq] at this
    simp [List.getElem?_eq_getElem (hl ▸ hjl), List.getElem?_eq_getElem (hl' ▸ hjl), this]
  · rename_i hn
    have : (vs.findIdx? fun b => decide (b = a)).isSome := by
      rw [List.findIdx?_isSome]; exact List.any_eq_true.2 ⟨a, ha, by simp⟩
    rw [hn] at this; cases this

/-- The shape of an instantiated signature, read through `shp`, is the shape of its instantiation at type arguments
    of the read shapes. -/
theorem FunDecl.shapeSubst_sig {D : DeclCtx} (hD : D.WellFormed) {f : String} {f_d : FunDecl}
    (hf : D.HasFunDecl f f_d) (shp : String → Shape) (βs βs' : List Lifetime) (κs κs' : List (Option Lifetime))
    {τs τp : List Ty} (hlτ : τs.length = f_d.typeVars.length)
    (hτ : τp.map Ty.shape = τs.map fun t => shapeSubst shp t.shape) :
    shapeSubst shp (f_d.sig βs κs τs).shape = (f_d.sig βs' κs' τp).shape := by
  have hwf := hD.funDecl hf
  have key : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      shapeSubst shp (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).shape =
        (τ.substDecl f_d.binders (κs'.map LftVar.ofOpt) τp).shape := by
    intro τ hτm
    have hτwf : τ.WellFormed D f_d.tyVarCtx := FunDecl.WellFormed.typesWf hwf τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτm ⊢
      rcases hτm with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
    rw [← Ty.subst_substParams, ← Ty.subst_substParams, Ty.shape_subst, Ty.shape_subst, shapeSubst_comp]
    refine shapeSubst_shape_congr τ fun a ha => ?_
    have ha' : a ∈ f_d.typeVars := by
      have := allTypeVars_of_wellFormed hτwf a ha
      simpa [FunDecl.tyVarCtx, TyVarCtx.names] using this
    exact ofParams_shape (by simpa [FunDecl.binders] using hlτ) hτ (by simpa [FunDecl.binders] using ha')
  rw [FunDecl.sig_eq, FunDecl.sig_eq]
  simp only [Ty.shape, shapeSubst, shapeSubsts_eq, List.map_map, Function.comp_def, Ty.shape_closeBody]
  congr 1
  · exact List.map_congr_left fun p hp => key _ (List.mem_append_left _ (List.mem_map_of_mem hp))
  · exact key _ (List.mem_append_right _ (by simp))

end Reading

end BorrowCheck.BL
