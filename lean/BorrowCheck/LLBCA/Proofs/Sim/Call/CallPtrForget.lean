module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrInstance
public import BorrowCheck.LLBCA.Proofs.Ghost.CollapseForget
public import BorrowCheck.LLBCA.Proofs.FnPtrFresh

@[expose] public section

/-!
# The forget clause of the type arguments of a pointer call (B18, WP2)

`Eval-CallPtr-Body-*` instantiates the type parameters of the callee with the collapse
`collapse(Γ, γ, τ_j)` of the type arguments `τ_j` stored in the function pointer and runs the
callee in `freeze_ptr(Γ₀)`, `Γ₀ = Γ.freshBelowGhost γ`. The forget clause of the callee requires
the forgettability of the collapsed type arguments there. It comes from the forget clause of the
pin of the function pointer (RC-21): forgettability of `collapse_{Γ',γ'}(τ_j)` in `Γ'_γ'` for a
fresh `γ'`, `Γ'` the extension of the pin's reading context opening the constraints `C_κ` of the
pinned signature. The call lifetimes `α⃗` satisfy `open(α⃗, C_κ)` in the typing context of the
pin (F-inst, as in `callPtr_pin_lifetimes`), which is `Γ` when `Γ` has no ghosts; the clause is
then transported to `freeze_ptr(Γ₀)` by `Forgettable.collapse_of_gammaClause_typing_at`.
-/

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (Lifetime)

/-- Every ordering of `Γ` holds between the endpoints collapsed in `Γ` in the body context
    `freeze_ptr(Γ₀)` of a pointer call. -/
theorem callPtr_collapse_lftLe {Γ : LLBCA.LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    {a b : Option Lifetime} (h : BC.LftLe Γ.toLftCtx a b) :
    BC.LftLe (Γ.freshBelowGhost γ).freezePtr.toLftCtx (BC.collapseLft Γ.toLftCtx γ a)
      (BC.collapseLft Γ.toLftCtx γ b) := by
  have h' := BC.collapse_lftLe_freshBelow (G := ∅) (γ := γ) h
  rw [show insert γ (∅ : Finset Lifetime) = {γ} from rfl,
    BC.LftCtx.killSet_freshBelow hγ] at h'
  exact (BC.Ctx.Le.freeze _).lftLe h'

/-- **The forget clause of the collapsed type arguments of a pointer call** (B18, WP2), for a
    context `Γ` with no ghosts. The pin of the visible type `τ_fn` of a function pointer to `f`,
    read in `Γ.freshBelow γ`, carries the forget clause of the stored type arguments at its
    signature instance (RC-21); the lifetimes `α⃗` of the call satisfy the opened constraints of
    that instance in `kill(Γ_γ, {γ}) = Γ` (F-inst), so every type argument that `f` declares
    forgettable has a forgettable collapse in the body context `freeze_ptr(Γ₀)`. -/
theorem callPtr_typeArg_collapse_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {γ : Lifetime} (hD : D.WellFormed) (hγ : γ ∉ Γ.live)
    (hng : Γ.ghosts = ∅) {f : String} {f_d : BC.FunDecl}
    {τs_v : List BC.Value} {τ_fn : BC.Value} {ν : SymbolId → SymbolId} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ_fnout : BC.Value}
    (hdecl : D.HasFunDecl f f_d) (hlenτv : τs_v.length = f_d.typeVars.length)
    (hwτs : ∀ τ ∈ τs_v, BC.Value.WellFormed D Δ.toBC τ) (hsym : ∀ τ ∈ τs_v, τ.symbols = ∅)
    (hpin : Pin D Δ (Γ.freshBelow γ) f τs_v τ_fn false)
    (hwτfn : BC.Value.WellFormed D Δ.toBC τ_fn)
    (hτfn : τ_fn.substSymbols ν = .fnPtr n C τs τ_fnout)
    {αs : List Lifetime} (hαlen : αs.length = n)
    (hsat : Γ.SatisfiesList (BC.LftVarConstraint.openFree (αs.map some) C)) :
    ∀ j τ, τs_v[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC (Γ.freshBelowGhost γ).freezePtr ∅ false
        (Value.collapse Γ.toLftCtx γ τ) := by
  classical
  intro j τ hj hfc
  obtain ⟨f_d₁, n', C', τs_k, τ_o, βs, κs, τs'', hdecl', hτeq, hβ, hκlen, hlen'', hreinst, hsub,
    -, hforget⟩ := hpin
  have hfd : f_d₁ = f_d := hdecl'.unique hdecl
  subst hfd
  -- the type arguments of the re-instantiation
  have hwτs'' : ∀ τ ∈ τs'', BC.Value.WellFormed D Δ.toBC τ := by
    intro τ hτ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
    exact (hreinst j (hlen'' ▸ hj)).wellFormed hD (hwτs _ (List.getElem_mem _))
  have hsym'' : ∀ τ ∈ τs'', τ.symbols = ∅ := by
    intro τ hτ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
    rw [(hreinst j (hlen'' ▸ hj)).symbols_eq]
    exact hsym _ (List.getElem_mem _)
  have hsigW := BC.FunDecl.sig_wellFormed hD hdecl (Δ := Δ.toBC) βs κs
    (hlen''.trans hlenτv) hwτs''
  have hsigS := BC.FunDecl.sig_symbols_empty (hD.2 f f_d₁ hdecl) (βs := βs) (αs := κs) hsym''
  have hwτfn' : BC.Value.WellFormed D Δ.toBC (.fnPtr n C τs τ_fnout) :=
    hτfn ▸ hwτfn.substSymbols ν
  set Θ : BC.LftCtx := Γ.toLftCtx.freshBelow γ with hΘ
  set Φ : BC.LftCtx := Θ.killSet (insert γ Γ.ghosts) with hΦ
  have hΦΓ : Φ = Γ.toLftCtx := by
    rw [hΦ, hng, hΘ]
    exact BC.LftCtx.killSet_freshBelow hγ
  -- the pin as a BC shared subtyping in the typing context `Φ`
  have hK : BC.SharedSubtype D Δ.toBC Φ (f_d₁.sig βs κs τs'') (.fnPtr n C τs τ_fnout) := by
    have h₀ : BC.SharedSubtype D Δ.toBC Φ (f_d₁.sig βs κs τs'') τ_fn :=
      hsub.pkill.toBC_le (BC.Ctx.Le.killSet_subset Θ (Finset.subset_insert γ Γ.ghosts))
    have h₁ := BC.SharedSubtype.substSymbols_of_compatRec (ρ := ν) (h := h₀) (hw := hsigW.toL)
      (hcv := hsigW.closed) (hcw := hwτfn.closed) hD
      (fun hw hl => BC.Value.WellFormedL.compat_substSymbols hw hl ν)
    rwa [BC.Value.substSymbols_eq_self_of_symbols _ hsigS, hτfn] at h₁
  have hsatΦ : Φ.SatisfiesList (BC.LftVarConstraint.openFree (αs.map some) C) := by
    rw [hΦΓ]
    exact hsat
  have hKs := hK
  simp only [BC.FunDecl.sig] at hKs
  obtain ⟨hn, -, -, hsatSig, -, -⟩ := BC.SharedSubtype.fnPtr_inst hD hKs hwτfn' hαlen hsatΦ
  rw [hΦΓ] at hsatSig
  -- the forget clause of the pin at a fresh `γ'`
  obtain ⟨γ', hγ'⟩ := Infinite.exists_notMem_finset ((Γ.freshBelow γ).live ∪ τ.allLifetimes)
  have hγ'live : γ' ∉ (Γ.freshBelow γ).live := fun h => hγ' (Finset.mem_union_left _ h)
  have hγ'τ : γ' ∉ τ.allLifetimes := fun h => hγ' (Finset.mem_union_right _ h)
  obtain ⟨C_κ, τs_s, τ_s, βs', hsig, hwτ, hfr, hf⟩ :=
    hforget γ' (BC.LftCtx.fresh_iff.mpr hγ'live) j τ hj hfc
  have hsig' := hsig
  simp only [BC.FunDecl.sig, BC.Value.fnPtr.injEq] at hsig'
  obtain ⟨hn', hCκ, -, -⟩ := hsig'
  rw [hCκ] at hsatSig
  have hfrX : ∀ β ∈ βs', β ∉ (Γ.freshBelow γ).lifetimes ∪ {γ'} ∪
      (f_d₁.sig βs κs τs'').allLifetimes ∪ τ.allLifetimes := by
    intro β hb hX
    have hm : β ∈ βs'.toFinset ∩ ((Γ.freshBelow γ).lifetimes ∪ {γ'} ∪
        (f_d₁.sig βs κs τs'').allLifetimes ∪ τ.allLifetimes) :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hb, hX⟩
    rw [hfr.2.2] at hm
    exact Finset.notMem_empty _ hm
  have hβ₀ : ∀ β ∈ βs', β ∉ (Γ.freshBelow γ).live := fun β hb hl =>
    hfrX β hb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hl)))))
  have hβC : ∀ β ∈ βs', β ∉ BC.LftVarConstraint.lifetimes C_κ := fun β hb hC => by
    have hs := (BC.Value.allLifetimes_fnPtr_components (n := n') (τs := τs_s) (τ := τ_s)).1 β hC
    rw [← hsig] at hs
    exact hfrX β hb (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
  have hγ'β : γ' ∉ βs' := fun hb =>
    hfrX γ' hb (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
  have hβτ : ∀ β ∈ βs', β ∉ τ.lifetimes := fun β hb hl =>
    hfrX β hb (Finset.mem_union_right _ (BC.Value.lifetimes_subset_allLifetimes τ hl))
  have hγ'τ' : γ' ∉ τ.lifetimes := fun hl => hγ'τ (BC.Value.lifetimes_subset_allLifetimes τ hl)
  have hlenβ' : βs'.length = αs.length := by rw [hfr.1, hαlen, ← hn, hn']
  have hle : BC.Ctx.Le (Γ.freshBelow γ).toLftCtx Γ.toLftCtx := by
    have h := BC.Ctx.Le.killSet_self (Γ.toLftCtx.freshBelow γ) {γ}
    rwa [BC.LftCtx.killSet_freshBelow hγ] at h
  rw [Value.collapse_eq_bc, BC.Value.collapse_eq_endDead] at hf
  rw [Value.collapse_eq_bc]
  exact BC.Forgettable.collapse_of_gammaClause_typing_at hD hle (callPtr_collapseCtx hγ)
    (fun h => callPtr_collapse_lftLe hγ h) hfr.2.1 hlenβ' hβ₀ hβC hsatSig hγ'live hγ'β hβτ hγ'τ'
    hwτ hf

end BorrowCheck.LLBCA.Call

end
