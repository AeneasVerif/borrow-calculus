module

public import BorrowCheck.LLBCA.Proofs.RawRepresentationEnv
public import BorrowCheck.LLBCA.Proofs.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

/-- EqModComp-Variants with unchanged type arguments and other variants. -/
theorem EqModComp.variants_same {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {n : Nat}
    {ts : List BC.Ty} {vs ws : List Value} {V : List (Option (List BC.Ty))}
    {x : Option (List BC.Ty)}
    (hwf : (BC.Ty.variants T ts (V.set n x)).WellFormed D Δ)
    (hnone : BC.Variants.lookup V n = none)
    (hr : EqModCompList D vs ws) :
    EqModComp D (.variants T n ts vs V) (.variants T n ts ws V) := by
  obtain ⟨-, ⟨T_d, hd, harity, hVlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hwf.toL
  rw [List.length_set] at hVlen
  refine .variants rfl rfl hd rfl harity.symm (fun _ _ => .refl) rfl hVlen.symm hnone
    (fun _ h => h) (fun m μs μs' h => ?_) (fun m μs μs' h l hl hl' => ?_) rfl
    (fun m μs' h => ?_) (fun m μs' h l hl hl' => ?_) hr
  · obtain ⟨h₁, h₂⟩ := h
    rw [h₁] at h₂
    cases h₂
    rfl
  · obtain ⟨h₁, h₂⟩ := h
    rw [h₁] at h₂
    cases h₂
    exact .refl
  · obtain ⟨h₁, h₂⟩ := h
    rw [h₁] at h₂
    cases h₂
  · obtain ⟨h₁, h₂⟩ := h
    rw [h₁] at h₂
    cases h₂

mutual


/-- A constructor application has no fold anchor and no fold flag (weak well-formedness), so
    `EqModComp-Adt` relates it to itself. -/
private theorem adt_flag_refl {cons φ : Bool} {ηs : List Lifetime} {ζ : Option Lifetime}
    (h : cons = true → ηs = [] ∧ ζ = none ∧ φ = false) : φ = (φ && !cons) := by
  cases cons with
  | false => simp
  | true => simp [(h rfl).2.2]

private theorem adt_cons_refl {cons φ : Bool} {ηs : List Lifetime} {ζ : Option Lifetime}
    (h : cons = true → ηs = [] ∧ ζ = none ∧ φ = false) :
    ηs ≠ [] → cons = false ∧ cons = false := by
  intro hne
  cases cons with
  | false => exact ⟨rfl, rfl⟩
  | true => exact absurd (h rfl).1 hne

private theorem adt_anchor_refl {cons φ : Bool} {ηs : List Lifetime} {ζ : Option Lifetime}
    (h : cons = true → ηs = [] ∧ ζ = none ∧ φ = false) : ζ = (if cons then none else ζ) := by
  cases cons with
  | false => simp
  | true => simp [(h rfl).2.1]

theorem EqModComp.refl_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hw : v.WeakWellFormed D Δ) : EqModComp D v v := by
  cases v with
  | lit q lv => exact .lit rfl rfl
  | ifThenElse s b v τ_i_0 τ =>
      exact .ifThenElse rfl rfl (EqModComp.refl_weak hw.1) (.refl)
  | fnPtr f τs τ_fn => exact .fnPtr rfl (.refl) rfl
  | resLoan =>
      exact .resLoan rfl rfl (.refl) (.refl)
        (fun t ht => (hw.2.2.2.2.2 t ht).2) (EqModComp.refl_weak hw.1)
  | resBorrow =>
      exact .resBorrow rfl rfl (.refl) (.refl)
        (fun t ht => (hw.2.2.2.2.2 t ht).2)
  | activatedResLoan =>
      exact .activatedResLoan rfl rfl (.refl) (.refl) (.refl)
        (EqModComp.refl_weak hw.2.1)
  | activatedResBorrow =>
      exact .activatedResBorrow rfl rfl (.refl) (.refl)
        (EqModComp.refl_weak hw.2.1)
  | cyclicResLoan =>
      exact .cyclicResLoan rfl rfl (.refl)
        (fun t ht => (hw.2.2 t ht).2) (EqModComp.refl_weak hw.1)
  | cyclicResBorrow =>
      exact .cyclicResBorrow rfl rfl (.refl) (.refl)
        (fun t ht => (hw.2.2.2.2.2 t ht).2)
  | var a v =>
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      exact .var rfl (EqModComp.refl_weak hv) rfl
  | tuple vs => exact .tuple rfl (EqModCompList.refl_weak hw) rfl
  | box v => exact .box rfl (EqModComp.refl_weak (v := v) hw) rfl
  | mutLoan vis ℓ α₀ α τ ts =>
      exact .mutLoan rfl (.refl) (fun t ht => (hw.2 t ht).2) rfl
  | mutBorrow ℓ α₀ α τ v =>
      exact .mutBorrow rfl (.refl) (EqModComp.refl_weak hw.2.1) rfl
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      exact .cyclicMutBorrow rfl (.refl) (.refl)
        (EqModComp.refl_weak hw.2.2.1) rfl
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 tp tc v =>
      exact .pinnedMutBorrow rfl (.reflOld rfl) (.reflOld rfl)
        (EqModComp.refl_weak hw.2.2.1) rfl
  | virtualMutLoan α₀ α v τ ts =>
      exact .virtualMutLoan rfl (EqModComp.refl_weak hw.1) (.refl)
        (fun t ht => (hw.2.2.2 t ht).2) rfl
  | fakeMutLoan α v => exact .fakeMutLoan rfl (EqModComp.refl_weak (v := v) hw) rfl
  | shrLoan vis ℓ α v => exact .shrLoan rfl (EqModComp.refl_weak (v := v) hw) rfl
  | shrBorrow ℓ α₀ τ₀ α τ => exact .shrBorrow rfl (.refl) (.refl) rfl
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      exact .cyclicMutLoan rfl (.refl) (fun t ht => (hw.2 t ht).2) rfl
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc ov =>
      cases ov with
      | none => exact .deadMutBorrow rfl (.refl) (.refl) (.none rfl rfl) rfl
      | some v =>
          exact .deadMutBorrow rfl (.refl) (.refl)
            (.some rfl (EqModComp.refl_weak hw.2.2.2.2.2.2.2.2) rfl) rfl
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => exact .deadShrBorrow rfl (.refl) (.none rfl rfl) rfl
      | some v =>
          exact .deadShrBorrow rfl (.refl)
            (.some rfl (EqModComp.refl_weak hw.2.2.2.2) rfl) rfl
  | bot ov τ =>
      cases ov with
      | none => exact .bot rfl (.refl) (.none rfl rfl) rfl
      | some v =>
          exact .bot rfl (.refl) (.some rfl (EqModComp.refl_weak hw.2.1) rfl) rfl
  | adt T n cons αs ts vs =>
      obtain ⟨Td, hd, hshape, hα, -, -, hcons, -⟩ := hw.1
      refine .adt rfl hshape hshape ?_ ?_ rfl
        (fun _ _ => .refl) (EqModCompList.refl_weak hw.2.1) (fun _ _ => rfl)
        (fun h => absurd rfl h)
        (adt_cons_refl hcons) (adt_flag_refl hcons) (adt_anchor_refl hcons) rfl
      · intro βs hβ γs θ he
        have hβ : βs = αs := by simpa using hβ
        exact ⟨Td, hd, (hα γs θ (hβ.symm.trans he)).1⟩
      · intro xs θ ys θ' hx hy
        exact Option.some.inj (hx.symm.trans hy)
  | variants T n ts vs V =>
      obtain ⟨hnone, ⟨T_d, -, -, hV, -⟩, hvs⟩ := hw
      exact EqModComp.variants_same hV hnone (EqModCompList.refl_weak hvs)
termination_by sizeOf v

theorem EqModCompList.refl_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (hw : Values.WeakWellFormed D Δ vs) : EqModCompList D vs vs := by
  cases vs with
  | nil => exact .nil rfl rfl
  | cons v vs =>
      exact .cons rfl (EqModComp.refl_weak hw.1) (EqModCompList.refl_weak hw.2) rfl
termination_by sizeOf vs

end

theorem EqModCompList.set_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} {i : Nat} {v w : Value}
    (hw : Values.WeakWellFormed D Δ vs) (hg : vs[i]? = some v)
    (hr : EqModComp D v w) : EqModCompList D vs (vs.set i w) := by
  induction vs generalizing i with
  | nil => simp at hg
  | cons u us ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          subst v
          exact .cons rfl hr (EqModCompList.refl_weak hw.2) rfl
      | succ i =>
          exact .cons rfl (EqModComp.refl_weak hw.1) (ih hw.2 hg) rfl

theorem Write.raw_repr {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out old new : Value} {P : PathElems}
    (h : Write v P new out) (hw : v.WeakWellFormed D Δ)
    (hr : Read v P old) (hnew : EqModComp D old new) :
    EqModComp D v out := by
  induction h generalizing old with
  | ifThenElse hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .ifThenElse rfl rfl (ih hw.1 (hr.after_child rfl) hnew) (.refl)
  | resLoan hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .resLoan rfl rfl (.refl) (.refl)
        (fun t ht => (hw.2.2.2.2.2 t ht).2) (ih hw.1 (hr.after_child rfl) hnew)
  | activatedResLoan hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .activatedResLoan rfl rfl (.refl) (.refl) (.refl)
        (ih hw.2.1 (hr.after_child rfl) hnew)
  | activatedResBorrow hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .activatedResBorrow rfl rfl (.refl) (.refl)
        (ih hw.2.1 (hr.after_child rfl) hnew)
  | cyclicResLoan hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .cyclicResLoan rfl rfl (.refl)
        (fun t ht => (hw.2.2 t ht).2) (ih hw.1 (hr.after_child rfl) hnew)
  | base hP hout =>
      subst hP; subst hout
      have he := hr.det (.base rfl rfl)
      subst old
      exact hnew
  | var hv hP hout h ih =>
      subst hv; subst hP; subst hout
      obtain ⟨τ, hl, ht, hc, hwc⟩ := hw
      exact .var rfl (ih hwc (hr.after_child rfl) hnew) rfl
  | derefBox hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .box rfl (ih hw (hr.after_child rfl) hnew) rfl
  | derefMutBorrow hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .mutBorrow rfl (.refl) (ih hw.2.1 (hr.after_child rfl) hnew) rfl
  | pinnedMutBorrow hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .pinnedMutBorrow rfl (.reflOld rfl) (.reflOld rfl)
        (ih hw.2.2.1 (hr.after_child rfl) hnew) rfl
  | cyclicMutBorrow hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .cyclicMutBorrow rfl (.refl) (.refl)
        (ih hw.2.2.1 (hr.after_child rfl) hnew) rfl
  | virtualMutLoan hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .virtualMutLoan rfl (ih hw.1 (hr.after_child rfl) hnew) (.refl)
        (fun t ht => (hw.2.2.2 t ht).2) rfl
  | fakeMutLoan hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .fakeMutLoan rfl (ih hw (hr.after_child rfl) hnew) rfl
  | shrLoan hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .shrLoan rfl (ih hw (hr.after_child rfl) hnew) rfl
  | bot hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .bot rfl (.refl) (.some rfl (ih hw.2.1 (hr.after_child rfl) hnew) rfl) rfl
  | deadMutBorrow hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .deadMutBorrow rfl (.refl) (.refl)
        (.some rfl (ih hw.2.2.2.2.2.2.2.2 (hr.after_child rfl) hnew) rfl) rfl
  | deadShrBorrow hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .deadShrBorrow rfl (.refl)
        (.some rfl (ih hw.2.2.2.2 (hr.after_child rfl) hnew) rfl) rfl
  | fieldTuple hv hg hP hout h ih =>
      subst hv; subst hP; subst hout
      exact .tuple rfl (EqModCompList.set_weak hw hg
        (ih (hw.get hg) (hr.after_child (by simp [Value.childAt, hg])) hnew)) rfl
  | fieldAdt hv hg hP hout h ih =>
      subst hv; subst hP; subst hout
      obtain ⟨Td, hd, hshape, hα, -, -, hcons, -⟩ := hw.1
      refine .adt rfl hshape hshape ?_ ?_ rfl
        (fun _ _ => .refl) (EqModCompList.set_weak hw.2.1 hg
        (ih (hw.2.1.get hg) (hr.after_child (by simp [Value.childAt, hg])) hnew))
        (fun _ _ => rfl) (fun h => absurd rfl h) (adt_cons_refl hcons) (adt_flag_refl hcons)
        (adt_anchor_refl hcons) rfl
      · intro βs hβ γs θ he
        simp at hβ
        exact ⟨Td, hd, (hα γs θ (hβ.symm.trans he)).1⟩
      · intro xs θ ys θ' hx hy
        exact Option.some.inj (hx.symm.trans hy)
  | fieldVariants hv hg hP hout h ih =>
      subst hv; subst hP; subst hout
      obtain ⟨hnone, ⟨T_d, -, -, hV, -⟩, hvs⟩ := hw
      exact EqModComp.variants_same hV hnone (EqModCompList.set_weak hvs hg
        (ih (hvs.get hg) (hr.after_child (by simp [Value.childAt, hg])) hnew))

theorem EnvEqModComp.refl_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) : EnvEqModComp D Ω Ω := by
  cases Ω with
  | mk elems U =>
      induction elems with
      | nil => exact .empty rfl rfl
      | cons e elems ih =>
          cases e with
          | frame =>
              exact .frame rfl (ih hw) rfl
          | binding b v =>
              have hv := hw (b, v) (by simp [Env.bindings])
              refine .binding rfl (EqModComp.refl_weak hv) (ih ?_) rfl
              intro p hp
              exact hw p (by simpa [Env.bindings] using Or.inr hp)

theorem EnvEqModComp.update {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {i : Nat} {v w : Value}
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (hl : Ω.lookup i = some v) (hr : EqModComp D v w) :
    EnvEqModComp D Ω (Ω.update i w) := by
  cases Ω with
  | mk elems U =>
      induction elems generalizing i with
      | nil => simp [Env.lookup, Env.bindings] at hl
      | cons e elems ih =>
          cases e with
          | frame =>
              exact .frame rfl (ih hw hl) rfl
          | binding b u =>
              have hu := hw (b, u) (by simp [Env.bindings])
              have htail : ∀ p ∈ (Env.mk elems U).bindings, p.2.WeakWellFormed D Δ := by
                intro p hp
                exact hw p (by simpa [Env.bindings] using Or.inr hp)
              cases i with
              | zero =>
                  have he : u = v := Option.some.inj hl
                  subst u
                  exact .binding rfl hr (EnvEqModComp.refl_weak htail) rfl
              | succ i =>
                  exact .binding rfl (EqModComp.refl_weak hu) (ih htail hl) rfl

theorem EnvSubtype.update_lookup_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v w : Value} (hl : Ω.lookup i = some v)
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet v w) :
    EnvSubtype D Δ Γ Ω (Ω.update i w) := by
  simp only [Env.lookup] at hl
  obtain ⟨⟨b, v₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
  dsimp at he
  subst v₀
  exact ⟨EnvSubtypeAux.update Ω.elems Ω.loanSet i b v w hget hsub
    (fun _ hp => Env.loanSet_subset_of_mem_bindings hp), rfl⟩

end BorrowCheck.LLBCA

end
