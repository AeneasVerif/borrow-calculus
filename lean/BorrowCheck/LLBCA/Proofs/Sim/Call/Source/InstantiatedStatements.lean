module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.RenamedStatements
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyNestedCall
public import BorrowCheck.LLBCA.Proofs.RenSubst
public import BorrowCheck.BC.Proofs.HR.CallPtrInst

/-! # Callee statements under the call instantiation

The raw transports of the callee's rvalue and nested-call evaluations along the call
instantiation `σ` (`evalRv_subst`, `evalCall_subst`, `evalCallPtr_subst`). The
function-pointer rvalue re-opens the binder of the signature at lifetimes fresh for the
caller side (`openedLftMap_morphism`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Opening a lifetime argument, then mapping, is opening the renamed argument at the
    image lifetimes. -/
theorem openFree_map {g σl : Lifetime → Lifetime} {βs βs' : List Lifetime}
    (hβ : βs.map g = βs') (α : BC.LftVar) (hfree : ∀ x, α = .free x → g x = σl x) :
    (BC.LftVar.openFree (βs.map some) α).map g =
      BC.LftVar.openFree (βs'.map some) (BC.LftVar.rename σl α) := by
  cases α with
  | free x =>
      simp only [BC.LftVar.openFree, BC.LftVar.open, BC.LftVar.toFree?,
        BC.LftVar.rename, Option.map_some, hfree x rfl]
  | bound b =>
      obtain ⟨d, i⟩ := b
      subst hβ
      simp only [BC.LftVar.openFree, BC.LftVar.open, BC.LftVar.rename]
      by_cases hd : d = 0
      · simp only [hd, if_true, List.getElem?_map]
        cases βs[i]? with
        | none => rfl
        | some β => rfl
      · simp only [hd, if_false, BC.LftVar.toFree?, Option.map_none]

/-- An opened lifetime argument outside the opened lifetimes is a lifetime of the
    arguments. -/
theorem mem_lifetimesOf_of_openFree {βs : List Lifetime} {αs : List BC.LftVar} {x : Lifetime}
    (h : some x ∈ BC.LftVar.openFreeList (βs.map some) αs) (hx : x ∉ βs) :
    x ∈ BC.LftVar.lifetimesOf αs := by
  obtain ⟨α, hα, he⟩ := List.mem_map.mp h
  cases α with
  | free y =>
      simp only [BC.LftVar.openFree, BC.LftVar.open,
        BC.LftVar.toFree?, Option.some.injEq] at he
      subst he
      simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
      exact ⟨_, hα, rfl⟩
  | bound b =>
      obtain ⟨d, i⟩ := b
      exfalso
      simp only [BC.LftVar.openFree, BC.LftVar.open] at he
      by_cases hd : d = 0
      · simp only [hd, if_true, List.getElem?_map] at he
        cases hb : βs[i]? with
        | none => simp only [hb, Option.map_none, BC.LftVar.toFree?, reduceCtorEq] at he
        | some β =>
            simp only [hb, Option.map_some, BC.LftVar.ofOpt, BC.LftVar.toFree?,
              Option.some.injEq] at he
            subst he
            exact hx (List.mem_of_getElem? hb)
      · simp only [hd, if_false, BC.LftVar.toFree?, reduceCtorEq] at he

/-- `openFree_map` for an optional lifetime variable (a constraint endpoint). -/
theorem openFreeOpt_map {g σl : Lifetime → Lifetime} {βs βs' : List Lifetime}
    (hβ : βs.map g = βs') (a : Option BC.LftVar)
    (hfree : ∀ x ∈ BC.LftVar.freeLifetimes a, g x = σl x) :
    (BC.LftVar.toFree? (a.bind (BC.LftVar.open (βs.map some) 0))).map g =
      BC.LftVar.toFree? ((a.map (BC.LftVar.rename σl)).bind
        (BC.LftVar.open (βs'.map some) 0)) := by
  cases a with
  | none => rfl
  | some α =>
      exact openFree_map hβ α (fun x hx => hfree x (by
        subst hx; simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))

private theorem not_mem_of_fresh {n : Nat} {βs : List Lifetime} {X : Finset Lifetime}
    (h : BC.Fresh n βs X) : ∀ x ∈ βs, x ∉ X := by
  intro x hx hX
  have : x ∈ βs.toFinset ∩ X := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx, hX⟩
  rw [h.2.2] at this
  exact Finset.notMem_empty _ this

/-- The lifetimes (outside the layout annotations) of an instance of the type
    variables at closed types are those of the instantiated type and of the types. -/
private theorem lifetimes_subst_ty_subset {ty : String → BC.Ty}
    (hcl : ∀ a, (ty a).ClosedIn []) {T : Finset Lifetime}
    (hT : ∀ a, (ty a).lifetimes ⊆ T) :
    ∀ w : BC.Ty, (w.subst (⟨id, ty⟩ : BC.RenSubst)).lifetimes ⊆ w.lifetimes ∪ T := by
  have hsh : (⟨id, ty⟩ : BC.RenSubst).shift = ⟨id, ty⟩ := BC.RenSubst.shift_eq_of_LC hcl
  have hid : (⟨id, ty⟩ : BC.RenSubst).applyLft = id := rfl
  have hlv : BC.LftVar.subst ((⟨id, ty⟩ : BC.RenSubst) : BC.Subst) = id := by
    funext α
    simp only [BC.RenSubst.lftVar_subst, hid, BC.LftVar.rename_id_fun, Option.map_id, id_eq]
  have hC : ∀ C : List BC.LftVarConstraint,
      C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename id),
        c.longer.map (BC.LftVar.rename id)⟩ : BC.LftVarConstraint)) = C := by
    intro C
    conv_rhs => rw [← List.map_id C]
    refine List.map_congr_left fun c _ => ?_
    simp only [BC.LftVar.rename_id_fun, Option.map_id, id_eq]
  have hlist : ∀ ws : List BC.Ty,
      (∀ w ∈ ws, (w.subst (⟨id, ty⟩ : BC.RenSubst)).lifetimes ⊆ w.lifetimes ∪ T) →
      (ws.map (BC.Ty.subst (⟨id, ty⟩ : BC.RenSubst))).foldl
          (fun acc τ => acc ∪ τ.lifetimes) ∅ ⊆
        ws.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ ∪ T := by
    intro ws ih x hx
    obtain hx | ⟨v, hv, hx⟩ := BC.Tys.mem_foldl_union_iff.mp hx
    · simp at hx
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      rcases Finset.mem_union.mp (ih w hw hx) with h | h
      · exact Finset.mem_union_left _ (BC.Tys.mem_foldl_union_iff.mpr (.inr ⟨w, hw, h⟩))
      · exact Finset.mem_union_right _ h
  refine BC.Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _; simp [BC.Ty.subst, BC.Ty.lifetimes]
  case symbolic => intro _ _; simp [BC.Ty.subst, BC.Ty.lifetimes]
  case bot => intro _ _; simp [BC.Ty.subst, BC.Ty.lifetimes]
  case var =>
    intro a
    simp only [BC.Ty.subst, BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy, BC.Ty.lifetimes,
      Finset.empty_union]
    exact hT a
  case mutBorrow =>
    intro α p c ihp ihc x hx
    have hp := @ihp x
    have hc := @ihc x
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst, hid,
      BC.Ty.lifetimes, BC.LftVar.rename_id_fun, Option.map_id,
      Finset.mem_union] at hx hp hc ⊢
    tauto
  case mutLoan =>
    intro α τ ih x hx
    have h := @ih x
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst, hid,
      BC.Ty.lifetimes, BC.LftVar.rename_id_fun, Option.map_id,
      Finset.mem_union] at hx h ⊢
    tauto
  case shrBorrow =>
    intro α τ ih x hx
    have h := @ih x
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst, hid,
      BC.Ty.lifetimes, BC.LftVar.rename_id_fun, Option.map_id,
      Finset.mem_union] at hx h ⊢
    tauto
  case shrLoan =>
    intro α τ ih x hx
    have h := @ih x
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst, hid,
      BC.Ty.lifetimes, BC.LftVar.rename_id_fun, Option.map_id,
      Finset.mem_union] at hx h ⊢
    tauto
  case resBorrow =>
    intro α p β f ihp ihf x hx
    have hp := @ihp x
    have hf := @ihf x
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst, hid,
      BC.Ty.lifetimes, BC.LftVar.rename_id_fun, Option.map_id,
      Finset.mem_union] at hx hp hf ⊢
    tauto
  case resLoan =>
    intro α p c β f ihp ihc ihf x hx
    have hp := @ihp x
    have hc := @ihc x
    have hf := @ihf x
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst, hid,
      BC.Ty.lifetimes, BC.LftVar.rename_id_fun, Option.map_id,
      Finset.mem_union] at hx hp hc hf ⊢
    tauto
  case box =>
    intro τ ih
    simpa only [BC.Ty.subst, BC.Ty.lifetimes] using ih
  case tuple =>
    intro τs ih
    simpa only [BC.Ty.subst, BC.Ty.lifetimes] using hlist τs ih
  case adt =>
    intro T αs τs ih x hx
    have h := @hlist τs ih x
    simp only [BC.Ty.subst, hlv, BC.Ty.lifetimes, List.map_id, Finset.mem_union] at hx h ⊢
    tauto
  case cons =>
    intro T n τs υs _ ihυ
    simpa only [BC.Ty.subst, BC.Ty.lifetimes] using hlist υs ihυ
  case fnPtr =>
    intro n C τs τ ihs ih x hx
    have hs := @hlist τs ihs x
    have h := @ih x
    simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst, hid,
      BC.RenSubst.coe_shift, BC.Ty.lifetimes, hsh, hC, Finset.mem_union] at hx hs h ⊢
    tauto
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ x hx
    have h₀ := @ih₀ x
    have h₁ := @ih₁ x
    simp only [BC.Ty.subst, BC.Ty.lifetimes, Finset.mem_union] at hx h₀ h₁ ⊢
    tauto
  case variants =>
    intro U τs V _ ihV x hx
    rw [BC.Ty.subst_variants, BC.Ty.mem_lifetimes_variants] at hx
    obtain ⟨ws, hws, w', hw', hxw⟩ := hx
    obtain ⟨υs, h₀, rfl⟩ := BC.Variants.some_mem_map_optMap.mp hws
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hw'
    rcases Finset.mem_union.mp (ihV υs h₀ υ hυ hxw) with h | h
    · exact Finset.mem_union_left _ (BC.Ty.mem_lifetimes_variants.mpr ⟨υs, h₀, υ, hυ, h⟩)
    · exact Finset.mem_union_right _ h

/-- **A function-pointer rvalue under the call instantiation.** The binder of the
    signature is re-opened at lifetimes `β⃗'` fresh for the target side; the forget
    clauses are transported along `openedLftMap_morphism`. -/
theorem evalRv_fnPtr_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.RenSubst} {Ω : BC.Env} {f : String} {f_d : BC.FunDecl} {n : Nat}
    {αs : List BC.LftVar} {τs : List BC.Ty} {βs : List Lifetime} {τ : BC.Ty}
    {C : List BC.LftVarConstraint} {τs' : List BC.Ty} {τ' : BC.Ty}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (hwf : ∀ υ : BC.Ty, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hallLive : ∀ υ : BC.Ty, υ.LiveLifetimes Ξ → (υ.subst σ).LiveLifetimes Γ)
    (hmove : ∀ υ : BC.Ty, υ.Moveable D Δ_d → (υ.subst σ).Moveable D Δ)
    (hcopyable : ∀ υ : BC.Ty, BC.Copyable D Δ_d υ → BC.Copyable D Δ (υ.subst σ))
    (Z : Finset Lifetime) (hZ : ∀ a, (σ.ty a).fullLifetimes ⊆ Z)
    (hforget : ∀ (Ξ₁ : BC.LftCtx) (βs : List Lifetime) (C : List BC.LftOptConstraint)
      (g : Lifetime → Lifetime) (a : BC.Ty), (∀ β ∈ βs, β ∉ Z) →
      FrozenForget.LftMorphism (Option.map g) Ξ₁ (Γ.extend βs C) → a.WellFormed D Δ_d →
      BC.Forgettable D Δ_d Ξ₁ ∅ false a →
      BC.Forgettable D Δ (Γ.extend βs C) ∅ false (a.subst (⟨g, σ.ty⟩ : BC.RenSubst)))
    (hsym : ∀ a : BC.Ty, a.symbolicIds = ∅ → (a.subst σ).symbolicIds = ∅)
    (hf : D.HasFunDecl f f_d) (hlα : αs.length = f_d.lifetimes.length)
    (hlτ : τs.length = f_d.typeVars.length)
    (hoff : ∀ y, y ∉ Ξ.lifetimes → σ.applyLft y ∉ Γ.lifetimes ∧ σ.applyLft y ∉ Z ∧
      ∀ x, σ.applyLft x = σ.applyLft y → x = y)
    (hfresh : BC.Fresh n βs (Ξ.lifetimes ∪ BC.LftVar.lifetimesOf αs ∪ BC.Tys.lifetimes τs))
    (hαs : ∀ α ∈ αs, BC.LftLiveOpt (Ξ.addLives βs) (BC.LftVar.openFree (βs.map some) α))
    (hτl : ∀ τ_j ∈ τs, τ_j.LiveLifetimes Ξ)
    (hτw : ∀ τ_j ∈ τs, τ_j.WellFormed D Δ_d)
    (hmv : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsMove j = true → τ_j.Moveable D Δ_d)
    (hcp : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsCopy j = true → BC.Copyable D Δ_d τ_j)
    (hfg : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
      BC.Forgettable D Δ_d (Ξ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) ∅
        false τ_j)
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbolicIds = ∅)
    (hsig : τ = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) αs) τs)
    (hshape : τ = BC.Ty.fnPtr n C τs' τ')
    (hCcl : BC.LftVarConstraint.Closed (BC.LftVarConstraint.open (βs.map some) 0 C)) :
    BC.EvalRv D Δ Γ (substEnv σ Ω) ((BC.Rvalue.fnPtr f n αs τs).subst σ) (τ.subst σ)
      (substEnv σ Ω) := by
  -- `β⃗` may occur in the layout annotations of `τ⃗` (`Rv-FnPtr` chooses them fresh for
  -- `lifetimes(τ⃗)` only), where the signature captures them: the binder is re-opened at
  -- their images `β⃗' = σ(β⃗)`, which capture the images of these occurrences.
  have hnotβ := not_mem_of_fresh hfresh
  have hβΞ' : ∀ β ∈ βs, β ∉ Ξ.lifetimes := fun β hβ h =>
    hnotβ β hβ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hL : σ.lft = σ.applyLft := rfl
  set X := Ξ.lifetimes ∪ BC.LftVar.lifetimesOf αs ∪ BC.Tys.fullLifetimes τs with hX
  set αs' := αs.map (BC.LftVar.rename σ.lft) with hαs'
  set τsT := τs.map (BC.Ty.subst σ) with hτsT
  set βs' := βs.map σ.lft with hβs'
  set ρ := σ.lft with hρdef
  have hρ : βs.map ρ = βs' := rfl
  -- the images of `β⃗` are only reached from `β⃗`
  have hinjβ : ∀ β ∈ βs, ∀ x, σ.lft x = σ.lft β → x = β :=
    fun β hβ x he => (hoff β (hβΞ' β hβ)).2.2 x he
  have hmemβ' : ∀ {y : Lifetime}, y ∈ βs' → ∃ β ∈ βs, σ.lft β = y := by
    intro y hy
    exact List.mem_map.mp hy
  have hfr' : BC.Fresh n βs' (Γ.lifetimes ∪ BC.LftVar.lifetimesOf αs' ∪
      BC.Tys.lifetimes τsT ∪ Z) := by
    refine ⟨by simp [βs', hfresh.1], ?_, ?_⟩
    · exact List.Nodup.map_on (fun x hx y hy he => hinjβ y hy x he) hfresh.2.1
    · refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨hyβ, hyY⟩ := Finset.mem_inter.mp hy
      obtain ⟨β, hβ, rfl⟩ := hmemβ' (List.mem_toFinset.mp hyβ)
      have hoffβ := hoff β (hβΞ' β hβ)
      simp only [Finset.mem_union] at hyY
      rcases hyY with ((hΓ | hα) | hτ) | hZ'
      · exact hoffβ.1 hΓ
      · simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap, hαs',
          List.mem_map] at hα
        obtain ⟨_, ⟨α, hα, rfl⟩, he⟩ := hα
        cases α with
        | free x =>
            simp only [BC.LftVar.rename, BC.LftVar.toFree?, Option.some.injEq] at he
            have hxβ := hinjβ β hβ x he
            subst hxβ
            refine hnotβ _ hβ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
            exact ⟨_, hα, rfl⟩
        | bound b => simp [BC.LftVar.rename, BC.LftVar.toFree?] at he
      · obtain hτ | ⟨v, hv, hτ⟩ := BC.Tys.mem_foldl_union_iff.mp hτ
        · simp at hτ
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
          rw [BC.Ty.subst_eq_substLifetimes_ty w σ] at hτ
          rcases Finset.mem_union.mp (lifetimes_subst_ty_subset hcl
            (fun a => (BC.Ty.lifetimes_subset_fullLifetimes _).trans (hZ a)) _ hτ) with h | h
          · rw [BC.Ty.lifetimes_substLifetimes] at h
            obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
            have hxβ := hinjβ β hβ x he
            subst hxβ
            exact hnotβ _ hβ (Finset.mem_union_right _
              (BC.Tys.mem_foldl_union_iff.mpr (.inr ⟨w, hw, hx⟩)))
          · exact hoffβ.2.1 h
      · exact hoffβ.2.1 hZ'
  obtain ⟨ω, hω⟩ := Infinite.exists_notMem_finset (Γ.lifetimes ∪ βs'.toFinset)
  set g' := openedLftMap σ.lft ρ βs βs' ω with hg'
  have hnotβ' := not_mem_of_fresh hfr'
  have hX1 : ∀ x, x ∉ βs → σ.lft x ∉ βs' := by
    intro x hxβ hmem
    obtain ⟨β, hβ, he⟩ := hmemβ' hmem
    exact hxβ (hinjβ β hβ x he.symm ▸ hβ)
  have hg'X : ∀ x ∈ X, g' x = σ.lft x := by
    intro x _
    by_cases hxβ : x ∈ βs
    · simp only [hg', openedLftMap, if_pos hxβ, hρdef]
    · simp only [hg', openedLftMap, if_neg hxβ, if_neg (hX1 x hxβ)]
  have hmapβ : βs.map g' = βs' := by
    rw [← hρ]
    exact List.map_congr_left (fun x hx => by simp only [hg', openedLftMap, if_pos hx])
  have hsig' : τ = f_d.sig βs (BC.LftVar.openFreeList (βs.map some) αs) τs :=
    hsig.trans (hf.fnSig_eq _ _ _)
  have hτX : ∀ v ∈ τs, ∀ x ∈ v.fullLifetimes, x ∈ X := fun v hv x hx =>
    Finset.mem_union_right _ ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨v, hv, hx⟩))
  have hsigX : ∀ x ∈ τ.fullLifetimes, x ∈ X := by
    intro x hx
    rw [hsig'] at hx
    by_contra hxX
    by_cases hxβ : x ∈ βs
    · exact BC.FunDecl.not_mem_fullLifetimes_sig f_d βs _ τs (Or.inl hxβ) hx
    · refine BC.FunDecl.not_mem_fullLifetimes_sig f_d βs _ τs (Or.inr ⟨fun hmem => ?_,
        fun v hv hxv => hxX (hτX v hv x hxv)⟩) hx
      exact hxX (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_lifetimesOf_of_openFree hmem hxβ)))
  have hτsub : ∀ v ∈ τs, v.subst (⟨g', σ.ty⟩ : BC.RenSubst) = v.subst σ := by
    intro v hv
    rw [BC.Ty.subst_eq_substLifetimes_ty v σ, BC.Ty.subst_eq_substLifetimes_ty v,
      BC.Ty.substLifetimes_congr v (fun x hx => hg'X x (hτX v hv x hx))]
  -- the instantiated signature
  have hE : τ.subst σ = f_d.sig βs' (BC.LftVar.openFreeList (βs'.map some) αs') τsT := by
    have h1 : τ.substLifetimes σ.lft = τ.substLifetimes g' :=
      BC.Ty.substLifetimes_congr τ (fun x hx => (hg'X x (hsigX x hx)).symm)
    have hτc : ∀ v ∈ τs, v.Closed := fun v hv => (hτw v hv).closed
    have hfrS : ∀ x ∈ βs', x ∉ ((f_d.sig βs (BC.LftVar.openFreeList (βs.map some) αs)
        τs).substLifetimes g').fullLifetimes := by
      intro x hx hmem
      rw [BC.Ty.fullLifetimes_substLifetimes] at hmem
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
      have hyβ : y ∉ βs := fun h =>
        BC.FunDecl.not_mem_fullLifetimes_sig f_d βs _ τs (Or.inl h) hy
      rw [← hsig'] at hy
      rw [hg'X y (hsigX y hy)] at hx
      exact hX1 y hyβ hx
    have h2 := BC.FunDecl.sig_substLifetimes_fresh hD hf hτc g' hmapβ hfr'.2.1 hfrS
    have hαmap : (BC.LftVar.openFreeList (βs.map some) αs).map (Option.map g') =
        BC.LftVar.openFreeList (βs'.map some) αs' := by
      simp only [BC.LftVar.openFreeList, hαs', List.map_map]
      refine List.map_congr_left (fun α hα => ?_)
      refine openFree_map hmapβ α (fun x hx => hg'X x ?_)
      subst hx
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
      exact ⟨_, hα, rfl⟩
    have hτmap : (τs.map (BC.Ty.substLifetimes g')).map
        (BC.Ty.subst (⟨id, σ.ty⟩ : BC.RenSubst)) =
        τsT := by
      simp only [List.map_map, hτsT]
      refine List.map_congr_left (fun v hv => ?_)
      rw [← hτsub v hv]
      exact (BC.Ty.subst_eq_substLifetimes_ty v ⟨g', σ.ty⟩).symm
    rw [BC.Ty.subst_eq_substLifetimes_ty τ σ, h1, hsig', h2, hαmap,
      sig_subst_ty hD hf hcl hfr'.2.1 ?_ _ (by simpa using hlτ), hτmap]
    intro a γ hγ hγa
    exact hnotβ' γ hγ (Finset.mem_union_right _ (hZ a hγa))
  have hlivemem : ∀ {K : BC.LftCtx} {x : Lifetime}, x ∈ K.live → x ∈ K.lifetimes := by
    intro K x h
    simp only [BC.LftCtx.lifetimes, Finset.mem_union]
    exact .inl h
  have hlenτ : τsT.length = f_d.typeVars.length := by simp [hτsT, hlτ]
  have hshape' : τ.subst σ = BC.Ty.fnPtr n
      (C.map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.lft),
        c.longer.map (BC.LftVar.rename σ.lft)⟩))
      (τs'.map (BC.Ty.subst σ.shift)) (τ'.subst σ.shift) := by
    rw [hshape, BC.Ty.subst]
    simp only [BC.RenSubst.lftVar_subst, BC.RenSubst.coe_shift]
    rfl
  have hCX : ∀ c ∈ C, ∀ x, x ∈ BC.LftVar.freeLifetimes c.shorter ∨
      x ∈ BC.LftVar.freeLifetimes c.longer → x ∈ X := by
    intro c hc x hx
    apply hsigX
    rw [hshape]
    exact BC.Ty.fullLifetimes_fnPtr_components.1 x
      (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, hx⟩)
  have hCeq : (BC.LftVarConstraint.openFree (βs.map some) C).map
      (fun c => (⟨c.shorter.map g', c.longer.map g'⟩ : BC.LftOptConstraint)) =
      BC.LftVarConstraint.openFree (βs'.map some)
        (C.map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.lft),
          c.longer.map (BC.LftVar.rename σ.lft)⟩)) := by
    simp only [BC.LftVarConstraint.openFree,
      BC.LftVarConstraint.open, List.map_map]
    refine List.map_congr_left (fun c hc => ?_)
    simp only [Function.comp_apply, BC.LftVarConstraint.toFree]
    rw [openFreeOpt_map hmapβ c.shorter (fun x hx => hg'X x (hCX c hc x (.inl hx))),
      openFreeOpt_map hmapβ c.longer (fun x hx => hg'X x (hCX c hc x (.inr hx)))]
  have hβΞ : ∀ β ∈ βs, β ∉ Ξ.live := fun β hβ hl =>
    hnotβ β hβ (Finset.mem_union_left _ (Finset.mem_union_left _ (hlivemem hl)))
  have hβ'Γ : ∀ β ∈ βs', β ∉ Γ.live := fun β hβ hl =>
    hnotβ' β hβ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (hlivemem hl))))
  have hωΓ : ω ∉ Γ.live := fun hl => hω (Finset.mem_union_left _ (hlivemem hl))
  have hωβ' : ω ∉ βs' := fun h => hω (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
  have hmorph := openedLftMap_morphism (g := σ.lft) (ρ := ρ) (ω := ω)
    (BC.LftVarConstraint.openFree (βs.map some) C) hm hlive hβΞ hβ'Γ hωΓ hωβ'
  rw [hCeq] at hmorph
  simp only [BC.Rvalue.subst]
  have hCcl' : BC.LftVarConstraint.Closed (BC.LftVarConstraint.open (βs'.map some) 0
      (C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename σ.lft),
        c.longer.map (BC.LftVar.rename σ.lft)⟩ : BC.LftVarConstraint)))) := by
    have hone : ∀ a : Option BC.LftVar,
        BC.LftVar.mapFree (Option.map σ.lft) a = a.map (BC.LftVar.rename σ.lft) := by
      intro a
      rcases a with _ | (x | y)
      · rfl
      · rfl
      · rfl
    have h := BC.LftVarConstraint.closed_openBody_mapFree (bs := βs) (bs' := βs')
      (by simp [βs']) (Option.map σ.lft) hCcl
    have hC : BC.LftVarConstraint.mapFree (Option.map σ.lft) C =
        C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename σ.lft),
          c.longer.map (BC.LftVar.rename σ.lft)⟩ : BC.LftVarConstraint)) := by
      simp only [BC.LftVarConstraint.mapFree]
      exact List.map_congr_left fun c _ => by rw [hone, hone]
    rwa [hC] at h
  refine .fnPtr rfl hf (by simpa [hαs'] using hlα) hlenτ ?_ (hE.trans (hf.fnSig_eq _ _ _).symm)
    ((hf.fnSig_eq _ _ _).trans (hE.symm.trans hshape')) ?_
    (BC.LftVarConstraint.openBody_eq_map_openFree hCcl') rfl ?_ ?_ ?_ ?_ ?_ ?_
  · refine hfr'.mono (fun x hx => ?_)
    simp only [Finset.mem_union] at hx ⊢
    tauto
  · intro i hi
    have hi' : i < αs.length := by simpa [hαs'] using hi
    have hα₀ : αs[i] ∈ αs := List.getElem_mem hi'
    simp only [List.getElem_map, BC.RenSubst.toSubst_renameLft]
    show BC.LftLiveOpt (Γ.addLives βs')
      (BC.LftVar.openFree (βs'.map some) (BC.LftVar.rename σ.lft αs[i]))
    generalize αs[i] = α₀ at hα₀ ⊢
    have hfree : ∀ x, α₀ = .free x → g' x = σ.lft x := by
      intro x hx
      subst hx
      refine hg'X x (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
      exact ⟨_, hα₀, rfl⟩
    rw [← openFree_map hmapβ α₀ hfree]
    have h0 := hαs α₀ hα₀
    generalize BC.LftVar.openFree (βs.map some) α₀ = a at h0 ⊢
    rcases a with _ | y
    · exact h0.elim
    · simp only [Option.map_some, BC.LftLiveOpt] at h0 ⊢
      rcases BC.LftLive.addLives_iff.mp h0 with hy | hy
      · have hyX : y ∈ X :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (hlivemem hy))
        rw [hg'X y hyX]
        exact BC.LftLive.addLives_iff.mpr (.inl (hlive y hy))
      · have hgy : g' y = ρ y := by simp only [hg', openedLftMap, if_pos hy]
        rw [hgy]
        refine BC.LftLive.addLives_iff.mpr (.inr ?_)
        rw [← hρ]
        exact List.mem_map_of_mem hy
  · intro j hj
    have hj' : j < τs.length := by simpa [hτsT] using hj
    simp only [List.getElem_map]
    exact hallLive _ (hτl _ (List.getElem_mem hj'))
  · intro j hj
    have hj' : j < τs.length := by simpa [hτsT] using hj
    simp only [List.getElem_map]
    exact hwf _ (hτw _ (List.getElem_mem hj'))
  · intro j hj hmj
    have hj' : j < τs.length := by simpa [hτsT] using hj
    simp only [List.getElem_map]
    exact hmove _ (hmv j _ (List.getElem?_eq_getElem hj') hmj)
  · intro j hj hcj
    have hj' : j < τs.length := by simpa [hτsT] using hj
    simp only [List.getElem_map]
    exact hcopyable _ (hcp j _ (List.getElem?_eq_getElem hj') hcj)
  · intro j hj hfj
    have hj' : j < τs.length := by simpa [hτsT] using hj
    simp only [List.getElem_map]
    rw [← hτsub _ (List.getElem_mem hj')]
    exact hforget _ βs' _ g' _ (fun β hβ hz => hnotβ' β hβ (Finset.mem_union_right _ hz))
      hmorph (hτw _ (List.getElem_mem hj')) (hfg j _ (List.getElem?_eq_getElem hj') hfj)
  · intro j hj
    have hj' : j < τs.length := by simpa [hτsT] using hj
    simp only [List.getElem_map]
    exact hsym _ (hτsym _ (List.getElem_mem hj'))

/-- **Rvalue evaluation under the call instantiation.** The hooks transport the
    side conditions of the rules; the forget clauses of a function-pointer rvalue are
    transported to the extension of the target context opening the signature. -/
theorem evalRv_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.RenSubst} {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (hwf : ∀ υ : BC.Ty, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hvalid : ∀ υ : BC.Ty, υ.ValidLifetimes Ξ → (υ.subst σ).ValidLifetimes Γ)
    (hallLive : ∀ υ : BC.Ty, υ.LiveLifetimes Ξ → (υ.subst σ).LiveLifetimes Γ)
    (hmove : ∀ υ : BC.Ty, υ.Moveable D Δ_d → (υ.subst σ).Moveable D Δ)
    (hcopyable : ∀ υ : BC.Ty, BC.Copyable D Δ_d υ → BC.Copyable D Δ (υ.subst σ))
    (hcopy : ∀ υ υ', BC.Copy D Δ_d υ υ' →
      ∃ υ_a, BC.Copy D Δ (υ.subst σ) υ_a ∧ CopyApprox D Δ Γ υ_a (υ'.subst σ))
    (Z : Finset Lifetime) (hZ : ∀ a, (σ.ty a).fullLifetimes ⊆ Z)
    (hforget : ∀ (Ξ₁ : BC.LftCtx) (βs : List Lifetime) (C : List BC.LftOptConstraint)
      (g : Lifetime → Lifetime) (a : BC.Ty), (∀ β ∈ βs, β ∉ Z) →
      FrozenForget.LftMorphism (Option.map g) Ξ₁ (Γ.extend βs C) → a.WellFormed D Δ_d →
      BC.Forgettable D Δ_d Ξ₁ ∅ false a →
      BC.Forgettable D Δ (Γ.extend βs C) ∅ false (a.subst (⟨g, σ.ty⟩ : BC.RenSubst)))
    (hsym : ∀ a : BC.Ty, a.symbolicIds = ∅ → (a.subst σ).symbolicIds = ∅)
    (hoff : ∀ y, y ∉ Ξ.lifetimes → σ.applyLft y ∉ Γ.lifetimes ∧ σ.applyLft y ∉ Z ∧
      ∀ x, σ.applyLft x = σ.applyLft y → x = y)
    (h : BC.EvalRv D Δ_d Ξ Ω rv τ Ω') (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_d) :
    ∃ τ_a, BC.EvalRv D Δ Γ (substEnv σ Ω) (rv.subst σ) τ_a (substEnv σ Ω') ∧
      CopyApprox D Δ Γ τ_a (τ.subst σ) := by
  have hL : σ.lft = σ.applyLft := by rfl
  have hex : ∀ {Ω₁ Ω₂ : BC.Env} {rv' : BC.Rvalue} {τ' : BC.Ty},
      BC.EvalRv D Δ Γ Ω₁ rv' τ' Ω₂ →
      ∃ τ_a, BC.EvalRv D Δ Γ Ω₁ rv' τ_a Ω₂ ∧ CopyApprox D Δ Γ τ_a τ' :=
    fun h => ⟨_, h, .refl rfl⟩
  cases h with
  | op he hop =>
      subst he
      obtain ⟨τ_a, hop', happ, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      simp only [BC.Rvalue.subst]
      exact ⟨τ_a, .op rfl hop', happ⟩
  | mutBorrow he ha hc hvalidP hb hge hwrite hτ =>
      subst he; subst hτ
      apply hex
      obtain ⟨α', hα', -⟩ := BC.LftLe.live_right hge _ rfl hb
      obtain rfl := Option.some.inj hα'
      have hwc := envAccess_wellFormed hw ha
      have hcp := (hc.closed_iff hD).mpr hwc.closed
      have hwp : _ := (hc.wellFormedL_iff hD hcp).mpr hwc.toL
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      simp only [BC.Rvalue.subst, BC.Ty.subst, BC.RenSubst.lftVar_subst, Option.map_some]
      refine .mutBorrow rfl ha' (compat_subst_of_closed hD hcl hwp.arityOk hc)
        (hvalid _ hvalidP) (hlive _ hb) (hm.le hge) ?_ rfl
      simpa only [BC.Ty.subst, BC.RenSubst.lftVar_subst, Option.map_some, hL, BC.LftVar.rename] using
        envWrite_subst (σ := σ) hwrite
  | resBorrow he ha hα hge hpc hpf hpLive hfLive hwrite hτ =>
      subst he; subst hτ
      apply hex
      have hwc := envAccess_wellFormed hw ha
      have hcp := (hpc.closed_iff hD).mpr hwc.closed
      have hwp : _ := (hpc.wellFormedL_iff hD hcp).mpr hwc.toL
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      simp only [BC.Rvalue.subst, BC.Ty.subst, BC.RenSubst.lftVar_subst, Option.map_some]
      refine .resBorrow rfl ha' (hlive _ hα) (hm.le hge)
        (compat_subst_of_closed hD hcl hwp.arityOk hpc)
        (compat_subst_of_closed hD hcl hwp.arityOk hpf)
        (hvalid _ hpLive) (hvalid _ hfLive) ?_ rfl
      simpa only [BC.Ty.subst, BC.RenSubst.lftVar_subst, Option.map_some, hL, BC.LftVar.rename] using
        envWrite_subst (σ := σ) hwrite
  | shrBorrowFresh he ha hb hge hvalidC hwrite hτ =>
      subst he; subst hτ
      apply hex
      obtain ⟨α', hα', -⟩ := BC.LftLe.live_right hge _ rfl hb
      obtain rfl := Option.some.inj hα'
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      simp only [BC.Rvalue.subst, BC.Ty.subst, BC.RenSubst.lftVar_subst, Option.map_some]
      refine .shrBorrowFresh rfl ha' (hlive _ hb) (hm.le hge)
        (hvalid _ hvalidC) ?_ rfl
      simpa only [BC.Ty.subst, BC.RenSubst.lftVar_subst, Option.map_some, hL, BC.LftVar.rename] using
        envWrite_subst (σ := σ) hwrite
  | shrBorrowBorrow he ha hb hge hproj hvalidC hτ =>
      subst he; subst hτ
      apply hex
      obtain ⟨α', hα', -⟩ := BC.LftLe.live_right hge _ rfl hb
      obtain rfl := Option.some.inj hα'
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa, BC.Ty.subst, BC.RenSubst.lftVar_subst, Option.map_some] at ha'
      have hp' := access_subst hm hlive hproj
      simp only [substCapa] at hp'
      simp only [BC.Rvalue.subst, BC.Ty.subst, BC.RenSubst.lftVar_subst, Option.map_some]
      exact .shrBorrowBorrow rfl ha' (hlive _ hb) (hm.le hge) hp'
        (hvalid _ hvalidC) rfl
  | shrBorrowLoan he ha hb hge hproj hvalidC hτ =>
      subst he; subst hτ
      apply hex
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa, BC.Ty.subst, BC.RenSubst.lftVar_subst, Option.map_some] at ha'
      have hp' := access_subst hm hlive hproj
      simp only [substCapa] at hp'
      simp only [BC.Rvalue.subst, BC.Ty.subst, BC.RenSubst.lftVar_subst, Option.map_some]
      exact .shrBorrowLoan rfl ha' (hlive _ hb) (hm.le hge) hp'
        (hvalid _ hvalidC) rfl
  | boolNot he hop hτ =>
      subst he; subst hτ
      obtain ⟨τ_a, hop', happ, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      simp only [BC.Ty.subst] at happ
      obtain rfl := happ.eq_lit
      apply hex
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact .boolNot rfl hop' rfl
  | binOpArith he hop₀ hop₁ hτ =>
      subst he; subst hτ
      obtain ⟨τ₀, hop₀', happ₀, -, hw₀⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₀ hw
      obtain ⟨τ₁, hop₁', happ₁, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₁ hw₀
      simp only [BC.Ty.subst] at happ₀ happ₁
      obtain rfl := happ₀.eq_lit
      obtain rfl := happ₁.eq_lit
      apply hex
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact .binOpArith rfl (by simpa only [BC.Ty.subst] using hop₀')
        (by simpa only [BC.Ty.subst] using hop₁') rfl
  | binOpCmp he hop₀ hop₁ hτ =>
      subst he; subst hτ
      obtain ⟨τ₀, hop₀', happ₀, -, hw₀⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₀ hw
      obtain ⟨τ₁, hop₁', happ₁, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₁ hw₀
      simp only [BC.Ty.subst] at happ₀ happ₁
      obtain rfl := happ₀.eq_lit
      obtain rfl := happ₁.eq_lit
      apply hex
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact .binOpCmp rfl (by simpa only [BC.Ty.subst] using hop₀')
        (by simpa only [BC.Ty.subst] using hop₁') rfl
  | binOpBoolCmp he hop₀ hop₁ hτ =>
      subst he; subst hτ
      obtain ⟨τ₀, hop₀', happ₀, -, hw₀⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₀ hw
      obtain ⟨τ₁, hop₁', happ₁, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₁ hw₀
      simp only [BC.Ty.subst] at happ₀ happ₁
      obtain rfl := happ₀.eq_lit
      obtain rfl := happ₁.eq_lit
      apply hex
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact .binOpBoolCmp rfl (by simpa only [BC.Ty.subst] using hop₀')
        (by simpa only [BC.Ty.subst] using hop₁') rfl
  | intNot he hop hτ =>
      subst he; subst hτ
      obtain ⟨τ_a, hop', happ, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      simp only [BC.Ty.subst] at happ
      obtain rfl := happ.eq_lit
      apply hex
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact .intNot rfl hop' rfl
  | intNeg he hop hsigned hτ =>
      subst he; subst hτ
      obtain ⟨τ_a, hop', happ, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      simp only [BC.Ty.subst] at happ
      obtain rfl := happ.eq_lit
      apply hex
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact .intNeg rfl hop' hsigned rfl
  | intCast he hop hτ =>
      subst he; subst hτ
      obtain ⟨τ_a, hop', happ, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      simp only [BC.Ty.subst] at happ
      obtain rfl := happ.eq_lit
      apply hex
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact .intCast rfl hop' rfl
  | boolCast he hop hτ =>
      subst he; subst hτ
      obtain ⟨τ_a, hop', happ, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      simp only [BC.Ty.subst] at happ
      obtain rfl := happ.eq_lit
      apply hex
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact .boolCast rfl hop' rfl
  | binOpBit he hop₀ hop₁ hτ =>
      subst he; subst hτ
      obtain ⟨τ₀, hop₀', happ₀, -, hw₀⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₀ hw
      obtain ⟨τ₁, hop₁', happ₁, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₁ hw₀
      simp only [BC.Ty.subst] at happ₀ happ₁
      obtain rfl := happ₀.eq_lit
      obtain rfl := happ₁.eq_lit
      apply hex
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact .binOpBit rfl (by simpa only [BC.Ty.subst] using hop₀')
        (by simpa only [BC.Ty.subst] using hop₁') rfl
  | binOpBoolBit he hop₀ hop₁ hτ =>
      subst he; subst hτ
      obtain ⟨τ₀, hop₀', happ₀, -, hw₀⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₀ hw
      obtain ⟨τ₁, hop₁', happ₁, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₁ hw₀
      simp only [BC.Ty.subst] at happ₀ happ₁
      obtain rfl := happ₀.eq_lit
      obtain rfl := happ₁.eq_lit
      apply hex
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact .binOpBoolBit rfl (by simpa only [BC.Ty.subst] using hop₀')
        (by simpa only [BC.Ty.subst] using hop₁') rfl
  | binOpShift he hop₀ hop₁ hτ =>
      subst he; subst hτ
      obtain ⟨τ₀, hop₀', happ₀, -, hw₀⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₀ hw
      obtain ⟨τ₁, hop₁', happ₁, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₁ hw₀
      simp only [BC.Ty.subst] at happ₀ happ₁
      obtain rfl := happ₀.eq_lit
      obtain rfl := happ₁.eq_lit
      apply hex
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact .binOpShift rfl (by simpa only [BC.Ty.subst] using hop₀')
        (by simpa only [BC.Ty.subst] using hop₁') rfl
  | new he hop hτ =>
      subst he; subst hτ
      obtain ⟨τ_a, hop', happ, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      simp only [BC.Rvalue.subst, BC.Ty.subst]
      exact ⟨_, .new rfl hop' rfl, .box rfl rfl happ⟩
  | fnPtr he hf hlα hlτ hfresh hsig hshape hαs hCo hΓ' hτl hτw hmv hcp hfg hτsym =>
      subst he; subst hΓ'
      obtain ⟨hCcl, hCo'⟩ := BC.LftVarConstraint.openFree_of_openBody_eq hCo
      subst hCo'
      apply hex
      exact evalRv_fnPtr_subst hD hm hlive hcl hwf hallLive hmove hcopyable Z hZ hforget hsym hf
        hlα hlτ hoff hfresh
        (fun α hα => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
          exact hαs i hi)
        (fun τ_j hτj => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτj
          exact hτl j hj)
        (fun τ_j hτj => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτj
          exact hτw j hj)
        (fun j τ_j hj hmj => by
          obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
          exact hmv j hj' hmj)
        (fun j τ_j hj hcj => by
          obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
          exact hcp j hj' hcj)
        (fun j τ_j hj hfj => by
          obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
          exact hfg j hj' hfj)
        (fun τ_j hτj => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτj
          exact hτsym j hj)
        hsig (hsig.trans hshape) hCcl

/-- A nested call transports its actual rule premises, including the nested
declaration's input/output substitution. -/
theorem evalCall_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.RenSubst} {Ω : BC.Env} {p : BC.Place} {f : String}
    {αs : List Lifetime} {τs : List BC.Ty} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hσcl : ∀ a, (σ.ty a).ClosedIn [])
    (hwf : ∀ υ : BC.Ty, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hvalid : ∀ υ : BC.Ty, υ.LiveLifetimes Ξ → (υ.subst σ).LiveLifetimes Γ)
    (hmove : ∀ υ : BC.Ty, υ.Moveable D Δ_d → (υ.subst σ).Moveable D Δ)
    (hcopyable : ∀ υ : BC.Ty, BC.Copyable D Δ_d υ → BC.Copyable D Δ (υ.subst σ))
    (hcopy : ∀ υ υ', BC.Copy D Δ_d υ υ' →
      ∃ υ_a, BC.Copy D Δ (υ.subst σ) υ_a ∧ CopyApprox D Δ Γ υ_a (υ'.subst σ))
    (hsub : ∀ a b : BC.Ty, a.WellFormedV D Δ_d → b.WellFormedV D Δ_d →
      BC.Subtype D Δ_d Ξ ∅ a b → BC.Subtype D Δ Γ ∅ (a.subst σ) (b.subst σ))
    (hforget : ∀ (a : BC.Ty) inside, a.WellFormedV D Δ_d →
      BC.Forgettable D Δ_d Ξ ∅ inside a → BC.Forgettable D Δ Γ ∅ inside (a.subst σ))
    (h : BC.EvalStmt D Δ_d Ξ Ω (.call p f αs τs ops) Out)
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormedV D Δ_d) :
    ∃ Ω', Out = {.state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ (substEnv σ Ω)
        (.call p f (αs.map σ.applyLft) (τs.map (BC.Ty.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.state .unit Γ (substEnv σ Ω')} ∧
      ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ_d := by
  cases h with
  | call he hd hα hty hmops hinputs hσf hαlive hargsLive hargsWF
      hconstraints hmv hcp hfg hΩs hzero hυs hops hargs hout ha hdrop hc hwrite hOut =>
      injection he with hp hf hαeq hτeq hopeq
      subst hp; subst hf; subst hαeq; subst hτeq; subst hopeq
      rename_i f_d m τ_out τ_dest π_dest Ω' σf Ωs υs
      subst hσf hmops
      have hargsWF' : ∀ τ ∈ τs, τ.WellFormed D Δ_d := by
        intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact hargsWF j hj
      rw [BC.Ty.subst_funSubstParams] at hout
      have hstates : ∀ k (hk : k ≤ ops.length), ∀ q ∈ Ωs[k].bindings,
          q.2.WellFormedV D Δ_d := by
        intro k
        induction k with
        | zero => intro hk; exact hzero ▸ hw
        | succ k ih =>
            intro hk
            exact (evalOp_wellFormed hD (hops k (by omega)) (ih (by omega))).2
      have hvals : ∀ k (hk : k < ops.length), υs[k].WellFormedV D Δ_d := by
        intro k hk
        exact (evalOp_wellFormed hD (hops k hk) (hstates k (by omega))).1
      have hsteps : ∀ k (hk : k < ops.length), ∃ υ_a,
          BC.EvalOp D Δ Γ (substEnv σ Ωs[k]) (ops[k].subst σ) υ_a
            (substEnv σ Ωs[k + 1]) ∧ CopyApprox D Δ Γ υ_a (υs[k].subst σ) := by
        intro k hk
        obtain ⟨υ_a, he, ha, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy
          (hops k hk) (hstates k (by omega))
        exact ⟨υ_a, he, ha⟩
      classical
      let υs_a : List BC.Ty :=
        List.ofFn fun k : Fin ops.length => (hsteps k.val k.isLt).choose
      have hwdest := envAccess_wellFormed (hstates ops.length (by omega)) ha
      have hdecltypes := (hD.funDecl hd).typesWf
      have houtput : f_d.output.WellFormed D f_d.tyVarCtx :=
        hdecltypes _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hwout : τ_out.WellFormed D Δ_d := by
        rw [hout]
        exact substFunDecl_wellFormed hD hty hargsWF' houtput
      have houtputEq : τ_out.subst σ =
          f_d.output.substFunDecl f_d (αs.map σ.applyLft) (τs.map (BC.Ty.subst σ)) := by
        rw [hout]
        exact substFunDecl_subst_of_wellFormed (Nat.le_of_eq hty.symm) houtput
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨Ω', hOut, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha)
        (hstates ops.length (by omega)) hc⟩
      refine .call (m := ops.length) (Ωs := Ωs.map (substEnv σ)) (υs := υs_a)
        rfl hd (by simpa using hα) (by simpa using hty) (by simp) (by simpa using hinputs) rfl
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simpa using hΩs)
        (by simpa only [List.getElem_map] using congrArg (substEnv σ) hzero) (by simp [υs_a])
        ?_ ?_ (by rw [BC.Ty.subst_funSubstParams]; exact houtputEq)
        (by simpa only [List.getElem_map] using ha')
        (hforget _ false hwdest hdrop) (compat_subst_of_closed hD hσcl hwout.arityOk hc)
        (by simpa only [List.getElem_map] using envWrite_subst hwrite) rfl
      · intro i hi
        simp only [List.getElem_map]
        exact hlive _ (hαlive i (by simpa using hi))
      · intro j hj
        simp only [List.getElem_map]
        exact hvalid _ (hargsLive j (by simpa using hj))
      · intro j hj
        simp only [List.getElem_map]
        exact hwf _ (hargsWF j (by simpa using hj))
      · intro c hc
        have h := hconstraints c hc
        rw [BC.FunDecl.substParams_lft, BC.FunDecl.substParams_lft] at h
        rw [BC.FunDecl.substParams_lft, BC.FunDecl.substParams_lft, lftSubst_map, lftSubst_map]
        exact hm.le h
      · intro j hj hmj
        simp only [List.getElem_map]
        exact hmove _ (hmv j (by simpa using hj) hmj)
      · intro j hj hcj
        simp only [List.getElem_map]
        exact hcopyable _ (hcp j (by simpa using hj) hcj)
      · intro j hj hfj
        have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact hforget _ false (hargsWF j hj').toV (hfg j hj' hfj)
      · intro k hk
        have hk' : k < ops.length := by simpa using hk
        simp only [List.getElem_map, υs_a, List.getElem_ofFn]
        exact (hsteps k hk').choose_spec.1
      · intro k hk
        have hk' : k < ops.length := by simpa using hk
        have hki : k < f_d.inputs.length := by omega
        have hτ : f_d.inputs[k].2.WellFormed D f_d.tyVarCtx :=
          hdecltypes _ (List.mem_append_left _ (List.mem_map.mpr
            ⟨f_d.inputs[k], List.mem_append_left _ (List.getElem_mem hki), rfl⟩))
        have hs := hargs k hk'
        rw [BC.Ty.subst_funSubstParams] at hs
        have hinst := substFunDecl_wellFormed (αs := αs) hD hty hargsWF' hτ
        have ht := hsub _ _ (hvals k hk') hinst.toV hs
        rw [substFunDecl_subst_of_wellFormed (Nat.le_of_eq hty.symm) hτ] at ht
        rw [BC.Ty.subst_funSubstParams]
        simp only [υs_a, List.getElem_ofFn]
        exact BC.SubtypeM.trans
          ((hsteps k hk').choose_spec.2.subtypeM (hwf _ (hvals k hk').toWF).toL _ _ _ _) ht
  | assign he => cases he
  | abort he => cases he
  | nop he => cases he
  | «return» he => cases he
  | «break» he => cases he
  | «continue» he => cases he
  | free he => cases he
  | switch he => cases he
  | switchSymbolic he => cases he
  | matchCons he => cases he
  | matchAdt he => cases he
  | matchVariants he => cases he
  | loop he => cases he
  | callPtr he => cases he

private theorem toFree?_map_rename (f : Lifetime → Lifetime) (a : Option BC.LftVar) :
    BC.LftVar.toFree? (a.map (BC.LftVar.rename f)) = (BC.LftVar.toFree? a).map f := by
  rcases a with _ | (x | b)
  · rfl
  · rfl
  · rfl

private theorem closedIn_map_rename (f : Lifetime → Lifetime) {C : List BC.LftVarConstraint}
    (h : BC.LftVarConstraint.Closed C) :
    BC.LftVarConstraint.Closed (C.map (fun c => ⟨c.shorter.map (BC.LftVar.rename f),
      c.longer.map (BC.LftVar.rename f)⟩)) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h₁, h₂⟩ := h c₀ hc₀
  refine ⟨?_, ?_⟩
  · rcases hs : c₀.shorter with _ | (x | b)
    · trivial
    · trivial
    · rw [hs] at h₁; exact h₁
  · rcases hl : c₀.longer with _ | (x | b)
    · trivial
    · trivial
    · rw [hl] at h₂; exact h₂

/-- A nested call through a function pointer transports its actual rule
premises: the operands, the liveness of the opened pointer type, and the
subtyping of each argument against the opened parameter type. -/
theorem evalCallPtr_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.RenSubst} {Ω : BC.Env} {p : BC.Place} {op : BC.Operand}
    {αs : List Lifetime} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hσcl : ∀ a, (σ.ty a).ClosedIn [])
    (hwf : ∀ υ : BC.Ty, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hmove : ∀ υ : BC.Ty, υ.Moveable D Δ_d → (υ.subst σ).Moveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy D Δ_d υ υ' →
      ∃ υ_a, BC.Copy D Δ (υ.subst σ) υ_a ∧ CopyApprox D Δ Γ υ_a (υ'.subst σ))
    (hsub : ∀ a b : BC.Ty, a.WellFormedV D Δ_d → b.WellFormedV D Δ_d →
      BC.Subtype D Δ_d Ξ ∅ a b → BC.Subtype D Δ Γ ∅ (a.subst σ) (b.subst σ))
    (hforget : ∀ (a : BC.Ty) inside, a.WellFormedV D Δ_d →
      BC.Forgettable D Δ_d Ξ ∅ inside a → BC.Forgettable D Δ Γ ∅ inside (a.subst σ))
    (hallLive : ∀ υ : BC.Ty, υ.LiveLifetimes Ξ → (υ.subst σ).LiveLifetimes Γ)
    (h : BC.EvalStmt D Δ_d Ξ Ω (.callPtr p op αs ops) Out)
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormedV D Δ_d) :
    ∃ Ω', Out = {.state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ (substEnv σ Ω)
        (.callPtr p (op.subst σ) (αs.map σ.applyLft) (ops.map (BC.Operand.subst σ)))
        {.state .unit Γ (substEnv σ Ω')} ∧
      ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ_d := by
  cases h with
  | @callPtr _ _ _ _ p₀ op₀ ops₀ m τ_out τ'_out τ_dest π_dest Ω' n C C_o αs₀ τs τs' Ωs υs
      he hΩs hop hαlen hαlive hτs' hτout hC hsat hcllive hcloutlive hmops hmτs hlenτs' hυs
      hops hargs ha hdrop hc hwrite hOut =>
      injection he with hp hopeq hαeq hopseq
      subst hp; subst hopeq; subst hαeq; subst hopseq; subst hτout; subst hmops
      obtain ⟨hCcl, hCo'⟩ := BC.LftVarConstraint.openFree_of_openBody_eq hC
      subst hCo'
      have hτs'eq : τs' = τs.map (BC.Ty.open (αs.map some)) := by
        apply List.ext_getElem?
        intro k
        rw [List.getElem?_map]
        cases hk : τs[k]? with
        | none =>
            have hle := List.getElem?_eq_none_iff.mp hk
            exact List.getElem?_eq_none_iff.mpr (by omega)
        | some τ_k =>
            obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
            simpa only [Option.map_some] using hτs' k hk'
      subst hτs'eq
      have hsh := BC.RenSubst.shift_eq_of_LC hσcl
      have hαmap : (αs.map some).map (·.map σ.lft) = (αs.map σ.applyLft).map some := by
        simp only [List.map_map]
        rfl
      have hopen : ∀ τ : BC.Ty, (τ.open (αs.map some)).subst σ =
          (τ.subst σ).open ((αs.map σ.applyLft).map some) := by
        intro τ
        rw [BC.Ty.subst_openLft hσcl, hαmap]
      obtain ⟨τ_fn, hop', happ, -, hw₁⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst, BC.RenSubst.coe_shift] at happ
      obtain rfl := happ.eq_fnPtr
      obtain ⟨hwfn, -⟩ := evalOp_wellFormed hD hop hw
      obtain ⟨-, hwτs, hwτout⟩ := hwfn.toLayout.fnPtr_at hD (γs := αs) hαlen
      have hstates : ∀ k (hk : k ≤ ops.length), ∀ q ∈ Ωs[k].bindings,
          q.2.WellFormedV D Δ_d := by
        intro k
        induction k with
        | zero => intro _; exact hw₁
        | succ k ih =>
            intro hk
            exact (evalOp_wellFormed hD (hops k (by omega)) (ih (by omega))).2
      have hvals : ∀ k (hk : k < ops.length), υs[k].WellFormedV D Δ_d := by
        intro k hk
        exact (evalOp_wellFormed hD (hops k hk) (hstates k (by omega))).1
      have hwdest := envAccess_wellFormed (hstates ops.length le_rfl) ha
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      simp only [hsh] at hop'
      have hc' := compat_subst_of_closed hD hσcl hwτout.arityOk hc
      rw [hopen] at hc'
      have hwrite' := envWrite_subst (σ := σ) hwrite
      rw [hopen] at hwrite'
      refine ⟨Ω', hOut, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha)
        (hstates ops.length le_rfl) hc⟩
      have hsteps : ∀ k (hk : k < ops.length), ∃ υ_a,
          BC.EvalOp D Δ Γ (substEnv σ Ωs[k]) (ops[k].subst σ) υ_a
            (substEnv σ Ωs[k + 1]) ∧ CopyApprox D Δ Γ υ_a (υs[k].subst σ) := by
        intro k hk
        obtain ⟨υ_a, he, ha, -, -⟩ := evalOp_subst hD hm hlive hwf hmove hcopy
          (hops k hk) (hstates k (by omega))
        exact ⟨υ_a, he, ha⟩
      classical
      let υs_a : List BC.Ty :=
        List.ofFn fun k : Fin ops.length => (hsteps k.val k.isLt).choose
      have hCcl' : BC.LftVarConstraint.Closed (BC.LftVarConstraint.open
          ((αs.map σ.applyLft).map some) 0
          (C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename σ.lft),
            c.longer.map (BC.LftVar.rename σ.lft)⟩ : BC.LftVarConstraint)))) := by
        rw [← hαmap, ← BC.LftVarConstraint.openLft_rename]
        exact closedIn_map_rename σ.lft hCcl
      refine .callPtr (m := ops.length) (Ωs := Ωs.map (substEnv σ)) (υs := υs_a)
        (τs' := (τs.map (BC.Ty.subst σ)).map
          (BC.Ty.open ((αs.map σ.applyLft).map some)))
        rfl (by simpa using hΩs) (by rw [List.getElem_map]; exact hop')
        (by simpa using hαlen) ?_ ?_ rfl (BC.LftVarConstraint.openBody_eq_map_openFree hCcl')
        ?_ ?_ ?_ (by simp) (by simpa using hmτs) (by simp) (by simp [υs_a]) ?_ ?_
        (by simpa only [List.getElem_map] using ha') (hforget _ false hwdest hdrop) hc'
        (by simpa only [List.getElem_map] using hwrite') rfl
      · intro i hi
        simp only [List.getElem_map]
        exact hlive _ (hαlive i (by simpa using hi))
      · intro k hk
        rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]
      · intro c hc₁
        rw [BC.LftVarConstraint.openFree, ← hαmap,
          ← BC.LftVarConstraint.openLft_rename, List.map_map] at hc₁
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc₁
        have h := hm.le (hsat _ (List.mem_map_of_mem (f := BC.LftVarConstraint.toFree) hc₀))
        simp only [Function.comp_apply, BC.LftVarConstraint.toFree, toFree?_map_rename]
        exact h
      · intro k hk
        have hk' : k < τs.length := by simpa using hk
        simp only [List.getElem_map]
        rw [← hopen]
        have hlk := hcllive k (by simpa using hk')
        rw [List.getElem_map] at hlk
        exact hallLive _ hlk
      · rw [← hopen]
        exact hallLive _ hcloutlive
      · intro k hk
        have hk' : k < ops.length := by simpa using hk
        simp only [List.getElem_map, υs_a, List.getElem_ofFn]
        exact (hsteps k hk').choose_spec.1
      · intro k hk
        have hk' : k < ops.length := by simpa using hk
        have hkτ : k < τs.length := by omega
        simp only [List.getElem_map, υs_a, List.getElem_ofFn]
        rw [← hopen]
        have ht := hsub _ _ (hvals k hk') (hwτs _ (List.getElem_mem hkτ)).toV
          (by simpa only [List.getElem_map] using hargs k hk')
        exact BC.SubtypeM.trans
          ((hsteps k hk').choose_spec.2.subtypeM (hwf _ (hvals k hk').toWF).toL _ _ _ _) ht
  | assign he => cases he
  | abort he => cases he
  | nop he => cases he
  | «return» he => cases he
  | «break» he => cases he
  | «continue» he => cases he
  | free he => cases he
  | switch he => cases he
  | switchSymbolic he => cases he
  | matchCons he => cases he
  | matchAdt he => cases he
  | matchVariants he => cases he
  | loop he => cases he
  | call he => cases he

theorem CopyApprox.substSymbolicIds {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ_a τ_i : BC.Ty} (h : CopyApprox D Δ Γ τ_a τ_i) (ρ : SymbolicId → SymbolicId) :
    CopyApprox D Δ Γ (τ_a.substSymbolicIds ρ) (τ_i.substSymbolicIds ρ) := by
  induction h with
  | refl he =>
      subst he
      exact .refl rfl
  | copy hc hv =>
      exact .copy (hc.substSymbolicIds ρ) ((allValidLifetimes_substSymbolicIds ρ Γ _).mpr hv)
  | tuple ha hi hlen hs ih =>
      subst ha; subst hi
      simp only [BC.Ty.substSymbolicIds]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) fun k hk => ?_
      simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk)
  | box ha hi hs ih =>
      subst ha; subst hi
      simp only [BC.Ty.substSymbolicIds]
      exact .box rfl rfl ih
  | cons ha hi hlen hs ih =>
      subst ha; subst hi
      simp only [BC.Ty.substSymbolicIds]
      refine .cons rfl rfl (by simpa only [List.length_map] using hlen) fun k hk => ?_
      simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk)
  | ifThenElse ha hi h₀ h₁ ih₀ ih₁ =>
      subst ha; subst hi
      simp only [BC.Ty.substSymbolicIds]
      exact .ifThenElse rfl rfl ih₀ ih₁
  | variants ha hi hlen hnone hlens hs ih =>
      subst ha; subst hi
      rw [BC.Ty.substSymbolicIds_variants, BC.Ty.substSymbolicIds_variants]
      refine .variants rfl rfl (by simpa only [List.length_map] using hlen) (fun n => by
        rw [BC.Variants.lookup_map_optMap_eq_none, BC.Variants.lookup_map_optMap_eq_none]
        exact hnone n) ?_ ?_
      · intro n ws ws' h
        obtain ⟨υs, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.1
        obtain ⟨υs', h₀', rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        simpa only [List.length_map] using hlens n υs υs' ⟨h₀, h₀'⟩
      · intro n ws ws' h k hk hk'
        obtain ⟨υs, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.1
        obtain ⟨υs', h₀', rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        simpa only [List.getElem_map] using
          ih n υs υs' ⟨h₀, h₀'⟩ k (by simpa using hk) (by simpa using hk')

/-- The value of an instantiated rvalue is below (in every enclosing shared-loan set and
    mode) a well-formed value `y` layout equivalent to the instantiated generic value;
    `y` is compatible with it and its validity follows from the value's. -/
def InstantiatedValueBelow (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (τ_a τ_i : BC.Ty) : Prop :=
  ∃ y, (∀ (Α : BC.LftSet) (m : BC.SubtypeMode), BC.SubtypeM D Δ Γ Α m τ_a y) ∧
    BC.Ty.LayoutEquivalent D y τ_i ∧ y.WellFormedV D Δ ∧ BC.Compat D y τ_a ∧
    (τ_a.ValidLifetimes Γ → y.ValidLifetimes Γ)

theorem evalRv_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Ty}
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Ty, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hraw : ∀ {E E' rv τ}, (∀ p ∈ E.bindings, p.2.WellFormedV D Δ_s) →
      BC.EvalRv D Δ_s Ξ E rv τ E' →
      ∃ τ_a, BC.EvalRv D Δ Γ (substEnv σ E) (rv.subst σ) τ_a (substEnv σ E') ∧
        CopyApprox D Δ Γ τ_a (τ.subst σ))
    (he : BC.EvalRv D Δ_s Ξ Ω rv τ Ω') (hsym : RvalueFnArgsSymbolFree rv)
    (hσsym : ∀ a, (σ.applyTy a).symbolicIds = ∅)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ))) :
    ∃ τ_a Ω_a', BC.EvalRv D Δ Γ Ω_a
        (instantiateRvalueWithSymbolicIds ν σ (rvalueWithSymbolicIds ρ rv)) τ_a Ω_a' ∧
      InstantiatedValueBelow D Δ Γ τ_a (instantiateValueWithSymbolicIds ν σ (τ.substSymbolicIds ρ)) ∧
      BC.Env.LayoutEquivalent D Ω_a'
        (instantiateEnvWithSymbolicIds ν σ (Ω'.substSymbolicIds ρ)) ∧
      τ_a.WellFormedV D Δ ∧ ∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ := by
  let θ : SymbolicId → SymbolicId := η.symm ∘ ρ
  have hconjV (v : BC.Ty) :
      ((v.substSymbolicIds θ).subst σ).substSymbolicIds η =
        instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ) := by
    rw [← BC.Ty.substSymbolicIds_comp]
    exact instantiateValueWithSymbolicIds_conjugate ν σ η hη (v.substSymbolicIds ρ)
  have hconjE (E : BC.Env) :
      (substEnv σ (E.substSymbolicIds θ)).substSymbolicIds η =
        instantiateEnvWithSymbolicIds ν σ (E.substSymbolicIds ρ) := by
    rw [← BC.Env.substSymbolicIds_comp]
    exact instantiateEnvWithSymbolicIds_conjugate ν σ η hη (E.substSymbolicIds ρ)
  have hwθ := env_wellFormed_substSymbolicIds θ hw
  obtain ⟨τ_r, Ω_r, he_r, hτ_r, hΩ_r, hwτ_r, hwΩ_r⟩ :=
    evalRv_renameSymbolicIds_layout θ hD he hsym hw (Ω.substSymbolicIds θ) hwθ (.refl _)
  obtain ⟨τ_c, he_i, happ⟩ := hraw hwθ he_r
  have hw_i := env_wellFormed_subst hσ hwθ
  obtain ⟨τ_a, Ω_a', he_a, hτ_a, hΩ_a, hwτ_a, hwΩ_a⟩ :=
    evalRv_renameSymbolicIds_layout η hD he_i
      (by simpa only [rvalueWithSymbolicIds_eq_self] using rvalueFnArgsSymbolFree_subst hσsym hsym)
      hw_i Ω_a hwa
      (by simpa only [hconjE] using hr)
  obtain ⟨hwτ, hwΩ⟩ := evalRv_wellFormed hD he hw
  have hτ_comp := (hτ_r.substRec hD (σ := σ) (substClosed_of_wellFormed hσ) hwτ_r.toL (hwτ.substSymbolicIds θ).toL).substSymbolicIds η
  have hΩ_comp := env_layout_substSymbolicIds
    (env_layout_subst hD hΩ_r σ (substClosed_of_wellFormed hσ) hwΩ_r (env_wellFormed_substSymbolicIds θ hwΩ)) η
  rw [hconjV τ] at hτ_comp
  rw [hconjE Ω'] at hΩ_comp
  have hwy : ((τ_r.subst σ).substSymbolicIds η).WellFormedV D Δ :=
    (subst_wellFormedV_of_full hσ _ hwτ_r).substSymbolicIds η
  have happη := happ.substSymbolicIds η
  obtain ⟨hwc, hcc⟩ := happη.wellFormed_compat hwy
  have hbelow : InstantiatedValueBelow D Δ Γ τ_a
      (instantiateValueWithSymbolicIds ν σ (τ.substSymbolicIds ρ)) := by
    refine ⟨_, fun Α m => ?_, hτ_comp, hwy, hcc.trans (hτ_a.compatV hD hwτ_a.toL hwc).symm,
      fun hv => happη.allValid ((hτ_a.allValidLifetimes Γ).mp hv)⟩
    exact BC.SubtypeM.trans
      (hτ_a.subtypeRecCS hD m Δ Γ Α hwτ_a.toWF.closed hwc.toWF.closed hwτ_a.toL hwc.toL).1
      (happη.subtypeM hwy.toL Δ Γ Α m)
  refine ⟨τ_a, Ω_a', ?_, hbelow, hΩ_a.trans hΩ_comp, hwτ_a, hwΩ_a⟩
  simpa only [rvalueWithSymbolicIds_eq_self, instantiateRvalueWithSymbolicIds_eq_subst] using he_a

theorem forgettable_instantiateRenamed
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {v : BC.Ty} {inside : Bool}
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Ty, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hraw : ∀ v : BC.Ty, ∀ inside, v.WellFormedV D Δ_s →
      BC.Forgettable D Δ_s Ξ ∅ inside v →
      BC.Forgettable D Δ Γ ∅ inside (v.subst σ))
    (hw : v.WellFormedV D Δ_s) (hf : BC.Forgettable D Δ_s Ξ ∅ inside v) :
    BC.Forgettable D Δ Γ ∅ inside (instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ)) := by
  let θ : SymbolicId → SymbolicId := η.symm ∘ ρ
  have hfθ := hf.substSymbolicIds_of_compatRec hD (compat_substSymbolicIds_cond θ) hw.toL hw.1
  have hfσ := hraw _ inside (hw.substSymbolicIds θ) hfθ
  have hwσ := subst_wellFormedV_of_full hσ _ (hw.substSymbolicIds θ)
  have hfη := hfσ.substSymbolicIds_of_compatRec hD (compat_substSymbolicIds_cond η) hwσ.toL hwσ.1
  have hconj :
      ((v.substSymbolicIds θ).subst σ).substSymbolicIds η =
        instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ) := by
    rw [← BC.Ty.substSymbolicIds_comp]
    exact instantiateValueWithSymbolicIds_conjugate ν σ η hη (v.substSymbolicIds ρ)
  simpa only [hconj] using hfη

theorem evalAssign_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {rv : BC.Rvalue} {Out : Set BC.Outcome}
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hσ : ∀ v : BC.Ty, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hrv : ∀ {E E' rv τ}, (∀ p ∈ E.bindings, p.2.WellFormedV D Δ_s) →
      BC.EvalRv D Δ_s Ξ E rv τ E' →
      ∃ τ_a, BC.EvalRv D Δ Γ (substEnv σ E) (rv.subst σ) τ_a (substEnv σ E') ∧
        CopyApprox D Δ Γ τ_a (τ.subst σ))
    (hf : ∀ v : BC.Ty, ∀ inside, v.WellFormedV D Δ_s →
      BC.Forgettable D Δ_s Ξ ∅ inside v →
      BC.Forgettable D Δ Γ ∅ inside (v.subst σ))
    (he : BC.EvalStmt D Δ_s Ξ Ω (.assign p rv) Out) (hsym : RvalueFnArgsSymbolFree rv)
    (hσsym : ∀ a, (σ.applyTy a).symbolicIds = ∅)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ))) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a
        (instantiateStatementWithSymbolicIds ν σ (statementWithSymbolicIds ρ (.assign p rv)))
        {.state .unit Γ Ω_a'} ∧
      EnvPendingLayout D Δ Γ Ω_a'
        (instantiateEnvWithSymbolicIds ν σ (Ω'.substSymbolicIds ρ)) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  cases he with
  | assign he hrv_s ha hdrop hc hwrite hOut =>
      cases he
      rename_i τ_rv Ω₁ τ_dest π_dest Ω₂
      obtain ⟨hwτ, hw₁⟩ := evalRv_wellFormed hD hrv_s hw
      have hwdest := envAccess_wellFormed hw₁ ha
      obtain ⟨τ_a, Ω_a₁, hrv_a, hτ_a, hΩ_a₁, hwτ_a, hwΩ_a₁⟩ :=
        evalRv_instantiateRenamed_layout ν ρ σ η hη hD hσ hrv hrv_s hsym hσsym hw Ω_a hwa hr
      have ha_i := envAccess_instantiateWithSymbolicIds ν σ η hη hm hlive (ha.substSymbolicIds ρ)
      simp only [substCapa] at ha_i
      obtain ⟨dest, ha_a, hdest⟩ := hΩ_a₁.access ha_i
      have hwdest_a := envAccess_wellFormed hwΩ_a₁ ha_a
      have hwτ_i := instantiateValueWithSymbolicIds_wellFormed ν σ η hη hσ
        (hwτ.substSymbolicIds ρ)
      have hwdest_i := instantiateValueWithSymbolicIds_wellFormed ν σ η hη hσ
        (hwdest.substSymbolicIds ρ)
      have hf_i := forgettable_instantiateRenamed ν ρ σ η hη hD hσ hf hwdest hdrop
      have hf_a := hdest.symm.forgettableV hD hwdest_i hwdest_a hf_i
      have hc_i := compat_instantiateRenamed ν ρ σ η hη hD hσ hwτ hwdest hc
      obtain ⟨y, hsub, hy, hwy, hcy, hvy⟩ := hτ_a
      have hc_y := (hy.compatV hD hwy.toL hwτ_i).trans
        (hc_i.trans (hdest.compatV hD hwdest_a.toL hwdest_i).symm)
      have hc_a := hcy.symm.trans hc_y
      have hwrite_i := envWrite_instantiateWithSymbolicIds ν σ η hη (hwrite.substSymbolicIds ρ)
      obtain ⟨Ω_m, hwrite_m, hΩ_m⟩ := hΩ_a₁.write hy hwrite_i
      obtain ⟨Ω_a₂, hwrite_a, hsubE, hvalE⟩ := envWrite_subtype_new hwrite_m hsub hvy
      refine ⟨Ω₂, Ω_a₂, hOut, ?_,
        ⟨Ω_m, hsubE, hvalE, envWrite_wellFormed hD hwrite_m (envAccess_read ha_a) hwΩ_a₁ hc_y,
          hΩ_m⟩,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw₁ hc,
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwΩ_a₁ hc_a⟩
      simp only [statementWithSymbolicIds, instantiateStatementWithSymbolicIds]
      exact .assign rfl hrv_a ha_a hf_a hc_a hwrite_a rfl
  | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | matchCons he | matchAdt he | matchVariants he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

theorem evalFree_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {Out : Set BC.Outcome}
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hσ : ∀ v : BC.Ty, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hf : ∀ v : BC.Ty, ∀ inside, v.WellFormedV D Δ_s →
      BC.Forgettable D Δ_s Ξ ∅ inside v →
      BC.Forgettable D Δ Γ ∅ inside (v.subst σ))
    (he : BC.EvalStmt D Δ_s Ξ Ω (.free p) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ))) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a
        (instantiateStatementWithSymbolicIds ν σ (statementWithSymbolicIds ρ (.free p)))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a'
        (instantiateEnvWithSymbolicIds ν σ (Ω'.substSymbolicIds ρ)) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  cases he with
  | free he ha hdrop hc hwrite hOut =>
      cases he
      rename_i τ π τ_b Ω'
      have hwbox := envAccess_wellFormed hw ha
      have hwτ := BC.Ty.WellFormedV.box_iff.mp hwbox
      have hwb : BC.Ty.WellFormedV D _ τ_b := (hc.wf_bwd hD hwbox.toWF).toV
      have ha_i := envAccess_instantiateWithSymbolicIds ν σ η hη hm hlive (ha.substSymbolicIds ρ)
      simp only [substCapa] at ha_i
      obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
      simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds] at hv
      obtain ⟨u, rfl, hu⟩ := hv.box_right
      have hwbox_a := envAccess_wellFormed hwa ha_a
      have hwu := BC.Ty.WellFormedV.box_iff.mp hwbox_a
      have hwτ_i := instantiateValueWithSymbolicIds_wellFormed ν σ η hη hσ (hwτ.substSymbolicIds ρ)
      have hwbox_i := instantiateValueWithSymbolicIds_wellFormed ν σ η hη hσ
        (hwbox.substSymbolicIds ρ)
      have hf_i := forgettable_instantiateRenamed ν ρ σ η hη hD hσ hf hwτ hdrop
      have hf_a := hu.symm.forgettableV hD hwτ_i hwu hf_i
      have hbox : BC.Ty.LayoutEquivalent D (.box u)
          (instantiateValueWithSymbolicIds ν σ ((.box τ : BC.Ty).substSymbolicIds ρ)) := by
        simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds]
        exact .box rfl rfl hu
      have hb₀ := compat_subst_wfl (σ := σ) hD (substClosed_of_wellFormed hσ) hwb.toL
        (hwb.substSymbolicIds ρ).toL (hwb.compat_substSymbolicIds ρ)
      have hb₁ := instantiateValueWithSymbolicIds_compat ν σ η hη hD hσ (hwb.substSymbolicIds ρ)
      have hc_i := compat_instantiateRenamed ν ρ σ η hη hD hσ hwb hwbox hc
      have hc_a := hb₀.trans (hb₁.trans
        (hc_i.trans (hbox.compatV hD hwbox_a.toL hwbox_i).symm))
      have hwrite_i := envWrite_instantiateWithSymbolicIds ν σ η hη (hwrite.substSymbolicIds ρ)
      obtain ⟨Ω_a', hwrite_a, hΩ_a⟩ := hr.write (.refl rfl) hwrite_i
      simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds] at hwrite_a
      refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a,
        envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.bot rfl hc),
        envWrite_wellFormed hD hwrite_a (envAccess_read ha_a) hwa (.bot rfl hc_a)⟩
      simp only [statementWithSymbolicIds, instantiateStatementWithSymbolicIds]
      exact .free rfl ha_a hf_a hc_a hwrite_a rfl
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | switch he | matchCons he | matchAdt he | matchVariants he | loop he | call he
  | switchSymbolic he | callPtr he => cases he

theorem evalCall_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {f : String} {αs : List Lifetime}
    {τs : List BC.Ty} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Ty, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hraw : ∀ {E E' p f αs τs ops},
      (∀ p ∈ E.bindings, p.2.WellFormedV D Δ_s) →
      BC.EvalStmt D Δ_s Ξ E (.call p f αs τs ops) {.state .unit Ξ E'} →
      BC.EvalStmt D Δ Γ (substEnv σ E)
        (.call p f (αs.map σ.applyLft) (τs.map (BC.Ty.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.state .unit Γ (substEnv σ E')})
    (he : BC.EvalStmt D Δ_s Ξ Ω (.call p f αs τs ops) Out)
    (hτsym : ∀ τ ∈ τs, τ.symbolicIds = ∅) (hσsym : ∀ a, (σ.applyTy a).symbolicIds = ∅)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ))) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a
        (instantiateStatementWithSymbolicIds ν σ (statementWithSymbolicIds ρ (.call p f αs τs ops)))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a'
        (instantiateEnvWithSymbolicIds ν σ (Ω'.substSymbolicIds ρ)) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  let θ : SymbolicId → SymbolicId := η.symm ∘ ρ
  have hconjV (v : BC.Ty) :
      ((v.substSymbolicIds θ).subst σ).substSymbolicIds η =
        instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ) := by
    rw [← BC.Ty.substSymbolicIds_comp]
    exact instantiateValueWithSymbolicIds_conjugate ν σ η hη (v.substSymbolicIds ρ)
  have hconjE (E : BC.Env) :
      (substEnv σ (E.substSymbolicIds θ)).substSymbolicIds η =
        instantiateEnvWithSymbolicIds ν σ (E.substSymbolicIds ρ) := by
    rw [← BC.Env.substSymbolicIds_comp]
    exact instantiateEnvWithSymbolicIds_conjugate ν σ η hη (E.substSymbolicIds ρ)
  have hwθ := env_wellFormed_substSymbolicIds θ hw
  obtain ⟨Ω', Ω_r, hOut, he_r, hΩ_r, hwΩ', hwΩ_r⟩ :=
    evalCall_renameSymbolicIds_layout θ hD he hτsym hw (Ω.substSymbolicIds θ) hwθ (.refl _)
  simp only [statementWithSymbolicIds] at he_r
  have he_i := hraw hwθ he_r
  have hw_i := env_wellFormed_subst hσ hwθ
  obtain ⟨Ω_i, Ω_a', hOut_i, he_a, hΩ_a, hwΩ_i, hwΩ_a⟩ :=
    evalCall_renameSymbolicIds_layout η hD he_i (fun τ hτ => by
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hτ
        obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
        refine value_subst_symbolicIds_empty hσsym ?_
        rw [BC.Ty.symbolicIds_substSymbolicIds, hτsym υ₀ hυ₀, Finset.image_empty]) hw_i Ω_a hwa
      (by simpa only [hconjE] using hr)
  have hΩ_i : Ω_i = substEnv σ Ω_r := state_singleton_env_eq hOut_i.symm
  subst Ω_i
  have hΩ_comp := env_layout_substSymbolicIds
    (env_layout_subst hD hΩ_r σ (substClosed_of_wellFormed hσ) hwΩ_r (env_wellFormed_substSymbolicIds θ hwΩ')) η
  rw [hconjE Ω'] at hΩ_comp
  refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a.trans hΩ_comp, hwΩ', hwΩ_a⟩
  simpa only [statementWithSymbolicIds, instantiateStatementWithSymbolicIds, List.map_map,
    Function.comp_def, operandWithSymbolicIds_eq_self, instantiateOperandWithSymbolicIds_eq_subst,
    hconjV] using he_a

theorem evalCallPtr_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω : BC.Env} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
    {ops : List BC.Operand} {Out : Set BC.Outcome}
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Ty, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hraw : ∀ {E E' p op αs ops},
      (∀ p ∈ E.bindings, p.2.WellFormedV D Δ_s) →
      BC.EvalStmt D Δ_s Ξ E (.callPtr p op αs ops) {.state .unit Ξ E'} →
      BC.EvalStmt D Δ Γ (substEnv σ E)
        (.callPtr p (op.subst σ) (αs.map σ.applyLft) (ops.map (BC.Operand.subst σ)))
        {.state .unit Γ (substEnv σ E')})
    (he : BC.EvalStmt D Δ_s Ξ Ω (.callPtr p op αs ops) Out)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (Ω_a : BC.Env) (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ))) :
    ∃ Ω' Ω_a',
      Out = {.state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ Ω_a
        (instantiateStatementWithSymbolicIds ν σ (statementWithSymbolicIds ρ (.callPtr p op αs ops)))
        {.state .unit Γ Ω_a'} ∧
      BC.Env.LayoutEquivalent D Ω_a'
        (instantiateEnvWithSymbolicIds ν σ (Ω'.substSymbolicIds ρ)) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s) ∧
      (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ) := by
  let θ : SymbolicId → SymbolicId := η.symm ∘ ρ
  have hconjE (E : BC.Env) :
      (substEnv σ (E.substSymbolicIds θ)).substSymbolicIds η =
        instantiateEnvWithSymbolicIds ν σ (E.substSymbolicIds ρ) := by
    rw [← BC.Env.substSymbolicIds_comp]
    exact instantiateEnvWithSymbolicIds_conjugate ν σ η hη (E.substSymbolicIds ρ)
  have hwθ := env_wellFormed_substSymbolicIds θ hw
  obtain ⟨Ω', Ω_r, hOut, he_r, hΩ_r, hwΩ', hwΩ_r⟩ :=
    evalCallPtr_renameSymbolicIds_layout θ hD he hw (Ω.substSymbolicIds θ) hwθ (.refl _)
  simp only [statementWithSymbolicIds] at he_r
  have he_i := hraw hwθ he_r
  have hw_i := env_wellFormed_subst hσ hwθ
  obtain ⟨Ω_i, Ω_a', hOut_i, he_a, hΩ_a, hwΩ_i, hwΩ_a⟩ :=
    evalCallPtr_renameSymbolicIds_layout η hD he_i hw_i Ω_a hwa
      (by simpa only [hconjE] using hr)
  have hΩ_i : Ω_i = substEnv σ Ω_r := state_singleton_env_eq hOut_i.symm
  subst Ω_i
  have hΩ_comp := env_layout_substSymbolicIds
    (env_layout_subst hD hΩ_r σ (substClosed_of_wellFormed hσ) hwΩ_r (env_wellFormed_substSymbolicIds θ hwΩ')) η
  rw [hconjE Ω'] at hΩ_comp
  refine ⟨Ω', Ω_a', hOut, ?_, hΩ_a.trans hΩ_comp, hwΩ', hwΩ_a⟩
  have happ : σ.applyLft = σ.lft := rfl
  simpa only [statementWithSymbolicIds, instantiateStatementWithSymbolicIds, List.map_map,
    Function.comp_def, operandWithSymbolicIds_eq_self, instantiateOperandWithSymbolicIds_eq_subst,
    happ] using he_a

end BorrowCheck.LLBCA.Call

end
