module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelowGhost
public import BorrowCheck.LLBCA.Proofs.Ghost.Collapse
public import BorrowCheck.LLBCA.Proofs.Ghost.GhostFresh

@[expose] public section

/-!
# The type arguments of a pointer call (B18, WP2)

`Eval-CallPtr-Body-Return` / `-Stop` instantiate the type parameters of the callee with the
collapse `collapse(kill(Γ₀, {γ}), γ, τ_j) = collapse(Γ, γ, τ_j)` of the type arguments `τ_j`
stored in the function pointer, and run the callee in `freeze_ptr(Γ₀)`,
`Γ₀ = Γ.freshBelowGhost γ`. The machine context `freeze_ptr(Γ₀)` and the typing context `Γ`
(where `γ` is dead and below every live lifetime of `Γ₀`) satisfy the requirements of the BC
collapse transports (`BC.CollapseCtx`, `BC/Proofs/Ghost/Collapse.lean`), from which the
well-formedness, liveness, moveability and callability of the collapsed type arguments follow
from the (*) conditions of the function-pointer well-formedness.
-/

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (Lifetime)

/-- The collapse requirements of a pointer call: machine context `freeze_ptr(Γ₀)`, typing
    context `kill(Γ₀, {γ}) = Γ`. -/
theorem callPtr_collapseCtx {Γ : LLBCA.LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    BC.CollapseCtx (Γ.freshBelowGhost γ).freezePtr.toLftCtx Γ.toLftCtx γ := by
  have h := BC.CollapseCtx.freshBelow_freeze (Γ := Γ.toLftCtx) (G := ∅) (γ := γ)
  rwa [show insert γ (∅ : Finset Lifetime) = {γ} from rfl,
    BC.LftCtx.killSet_freshBelow hγ] at h

/-- **The collapsed type argument of a pointer call** is well formed, symbol-free, live and
    callable in the body context `freeze_ptr(Γ₀)`, from the (*) conditions of the
    function-pointer well-formedness (validity and callability reading `∅` as live, in any
    context). -/
theorem callPtr_typeArg_collapse {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {γ : Lifetime} (hD : D.WellFormed) (hγ : γ ∉ Γ.live) {Ξ : BC.LftCtx} {τ : BC.Value}
    (hw : BC.Value.WellFormed D Δ.toBC τ) (hsym : τ.symbols = ∅)
    (hval : τ.AllValidLifetimes Ξ)
    (hcall : τ.CallableAt (live := BC.LftLiveOpt) D Δ.toBC Ξ) :
    BC.Value.WellFormed D Δ.toBC (Value.collapse Γ.toLftCtx γ τ) ∧
      (Value.collapse Γ.toLftCtx γ τ).symbols = ∅ ∧
      (Value.collapse Γ.toLftCtx γ τ).AllLiveLifetimes (Γ.freshBelowGhost γ).freezePtr ∧
      (Value.collapse Γ.toLftCtx γ τ).Callable D Δ.toBC (Γ.freshBelowGhost γ).freezePtr := by
  have hc := callPtr_collapseCtx hγ
  rw [Value.collapse_eq_bc]
  exact ⟨BC.Value.WellFormed.collapse hD hw,
    by rw [BC.Value.collapse, BC.Value.symbols_mapOptLifetimesNoLayout]; exact hsym,
    BC.Value.AllLiveLifetimes.collapse hc hval, BC.Value.CallableAt.collapse hc hcall⟩

/-- The move clause of a collapsed type argument. -/
theorem callPtr_typeArg_collapse_moveable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {γ : Lifetime} (hD : D.WellFormed) {Ξ : BC.LftCtx} {τ : BC.Value}
    (hw : BC.Value.WellFormed D Δ.toBC τ)
    (hcall : τ.CallableAt (live := BC.LftLiveOpt) D Δ.toBC Ξ)
    (hm : τ.isMoveable D Δ.toBC) :
    (Value.collapse Γ.toLftCtx γ τ).isMoveable D Δ.toBC := by
  rw [Value.collapse_eq_bc]
  exact BC.Value.isMoveable.collapse hD (fun ρ _ _ h => (BC.LftLiveOpt.substLifetimes_iff ρ).mpr h)
    hcall hw hm

/-! ### The lifetime instance of a pointer call -/

/-- Closing a lifetime of `β⃗` removes it from the free lifetimes. -/
theorem _root_.BorrowCheck.BC.LftVar.not_mem_freeLifetimes_closeLft_mem {k : Nat}
    {βs : List Lifetime} {x : Lifetime} (hx : x ∈ βs) (a : Option BC.LftVar) :
    x ∉ BC.LftVar.freeLifetimes (a.map (BC.LftVar.closeLft k βs)) := by
  rcases a with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  · simp only [Option.map_some, BC.LftVar.closeLft]
    cases h : βs.idxOf? γ with
    | none =>
        simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?, Option.toList_some,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
        rintro rfl
        exact absurd (List.idxOf?_eq_none_iff.mp h) (by simpa using hx)
    | some i => simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  · simp [BC.LftVar.closeLft, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]

/-- **Opening `close(β⃗, E)` at `α⃗` renames `β⃗` to `α⃗`.** -/
theorem _root_.BorrowCheck.BC.LftOptConstraint.openFree_closeBody_rename {βs αs : List Lifetime}
    {ρ : Lifetime → Lifetime} (hmap : βs.map ρ = αs) (hfix : ∀ x, x ∉ βs → ρ x = x)
    (E : List BC.LftOptConstraint) :
    BC.LftVarConstraint.openFree (αs.map some) (BC.LftOptConstraint.closeBody βs E) =
      BC.LftOptConstraint.substLifetimes ρ E := by
  have h := BC.LftVarConstraint.substLifetimes_openFree ρ βs (BC.LftOptConstraint.closeBody βs E)
  rw [BC.LftOptConstraint.openFree_closeBody, hmap] at h
  rw [h, BC.LftVarConstraint.substLifetimes_eq_self]
  intro x hx
  refine hfix x fun hxβ => ?_
  obtain ⟨c, hc, hm⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hx
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
  rcases hm with hm | hm
  · exact BC.LftVar.not_mem_freeLifetimes_closeLft_mem hxβ _ hm
  · exact BC.LftVar.not_mem_freeLifetimes_closeLft_mem hxβ _ hm

/-- **The collapse keeps the orderings of a killed context.** In the typing context
    `Φ = kill(Θ, G)`, with `γ` dead there and below every lifetime live there, an ordering
    of `Φ` holds between the collapsed endpoints in the machine context `Θ`: a live source is
    an ordering of `Θ` (`LftLe.killSet_live_inv`), a dead source collapses to `γ`. -/
theorem collapse_lftLe_of_killSet {Θ : BC.LftCtx} {G : Finset Lifetime} {γ : Lifetime}
    (hc : BC.CollapseCtx Θ (Θ.killSet G) γ) {a b : Option Lifetime}
    (h : BC.LftLe (Θ.killSet G) a b) :
    BC.LftLe Θ (BC.collapseLft (Θ.killSet G) γ a) (BC.collapseLft (Θ.killSet G) γ b) := by
  by_cases ha : BC.LftDead (Θ.killSet G) a
  · rw [BC.collapseLft_of_dead ha]
    rcases BC.CollapseCtx.collapse_cases (Θ.killSet G) γ b with hb | ⟨y, hb, hy⟩
    · rw [hb]; exact .refl rfl
    · rw [hb]; exact hc.below y hy
  · have hlive : BC.LftLiveNonempty (Θ.killSet G) a := by
      rcases a with _ | x
      · exact absurd .empty ha
      · by_contra hn; exact ha (.mem hn)
    exact hc.lftLe (h.killSet_live_inv hlive)

/-- Instantiating a bound lifetime commutes with any map of the arguments. -/
theorem _root_.BorrowCheck.BC.TypeDecl.lftArg_map_of_bound {L L' : Type} {T_d : BC.TypeDecl}
    {αs : List (Option L)} (g : Option L → Option L') (hlen : αs.length = T_d.lifetimes.length)
    {s : Lifetime} (hs : ∃ b ∈ T_d.lifetimes, b.name = s) :
    T_d.lftArg (αs.map g) s = g (T_d.lftArg αs s) := by
  unfold BC.TypeDecl.lftArg
  cases h : T_d.lifetimes.findIdx? (fun b => b.name = s) with
  | none =>
      obtain ⟨b, hb, rfl⟩ := hs
      exact absurd (List.findIdx?_eq_none_iff.mp h b hb) (by simp)
  | some i =>
      have hi : i < αs.length := hlen ▸ (List.findIdx?_eq_some_iff_getElem.mp h).1
      simp [List.getElem?_map, List.getElem?_eq_getElem hi]

/-- **The lifetime instance of a pointer call** (B18, WP2). The pin of the visible type
    `τ_fn = fn⟨n, C⟩(τ⃗) → τ_out` of a function pointer to `f`, read in `Γ.freshBelow γ`,
    relates a re-instantiation `sig(f)[β⃗, κ⃗, τ⃗'']` of the signature of `f` to `τ_fn` by shared
    subtyping; opened at the lifetimes `α⃗` of the statement, which satisfy the constraints
    `open(α⃗, C)` (F-inst, in the typing context `Φ = kill(Γ₀, ghosts(Γ) ∪ {γ})`), it instantiates
    the lifetime parameters of `f` by `κ⃗' = κ⃗[β⃗ ↦ α⃗]`, which satisfy the constraints of `f` in
    `Φ`. The instance `lγ = collapse_Φ(κ⃗')` (the ghost `γ` exactly where `κ'_i` is dead in `Φ`)
    is live in `Γ₀ = Γ.freshBelowGhost γ` and satisfies the constraints of `f` there
    (`collapse_lftLe_of_killSet`). The pinned signature has one input per parameter type of the
    visible type. -/
theorem callPtr_pin_lifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {γ : Lifetime} (hD : D.WellFormed) {f : String} {f_d : BC.FunDecl}
    {τs_v : List BC.Value} {τ_fn : BC.Value} {ν : SymbolId → SymbolId} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ_fnout : BC.Value}
    (hdecl : D.HasFunDecl f f_d) (hlenτv : τs_v.length = f_d.typeVars.length)
    (hwτs : ∀ τ ∈ τs_v, BC.Value.WellFormed D Δ.toBC τ) (hsym : ∀ τ ∈ τs_v, τ.symbols = ∅)
    (hpin : Pin D Δ (Γ.freshBelow γ) f τs_v τ_fn false)
    (hwτfn : BC.Value.WellFormed D Δ.toBC τ_fn)
    (hτfn : τ_fn.substSymbols ν = .fnPtr n C τs τ_fnout)
    {αs : List Lifetime} (hαlen : αs.length = n)
    (hsat : Γ.SatisfiesList (BC.LftVarConstraint.openFree (αs.map some) C)) :
    ∃ lγ : List Lifetime, lγ.length = f_d.lifetimes.length ∧
      (∀ α ∈ lγ, BC.LftLive (Γ.freshBelowGhost γ) α) ∧
      τs.length = f_d.inputs.length ∧
      (∀ c ∈ f_d.lifetimeConstraints,
        BC.LftLe (Γ.freshBelowGhost γ) (f_d.lftSubst lγ c.shorter)
          (f_d.lftSubst lγ c.longer)) := by
  classical
  obtain ⟨f_d₁, n', C', τs_k, τ_o, βs, κs, τs'', hdecl', -, hβ, hκlen, hlen'', hreinst, hsub,
    -⟩ := hpin
  rw [hdecl'.unique hdecl] at hsub hκlen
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
  have hsigS := BC.FunDecl.sig_symbols_empty (hD.2 f f_d hdecl) (βs := βs) (αs := κs) hsym''
  have hwτfn' : BC.Value.WellFormed D Δ.toBC (.fnPtr n C τs τ_fnout) :=
    hτfn ▸ hwτfn.substSymbols ν
  set Θ : BC.LftCtx := Γ.toLftCtx.freshBelow γ with hΘ
  set Φ : BC.LftCtx := Θ.killSet (insert γ Γ.ghosts) with hΦ
  have hc : BC.CollapseCtx Θ Φ γ := BC.CollapseCtx.freshBelow
  -- the pin as a BC shared subtyping in the typing context `Φ`
  have hK : BC.SharedSubtype D Δ.toBC Φ (f_d.sig βs κs τs'') (.fnPtr n C τs τ_fnout) := by
    have h₀ : BC.SharedSubtype D Δ.toBC Φ (f_d.sig βs κs τs'') τ_fn :=
      hsub.pkill.toBC_le (BC.Ctx.Le.killSet_subset Θ (Finset.subset_insert γ Γ.ghosts))
    have h₁ := BC.SharedSubtype.substSymbols_of_compatRec (ρ := ν) (h := h₀) (hw := hsigW.toL)
      (hcv := hsigW.closed) (hcw := hwτfn.closed) hD
      (fun hw hl => BC.Value.WellFormedL.compat_substSymbols hw hl ν)
    rwa [BC.Value.substSymbols_eq_self_of_symbols _ hsigS, hτfn] at h₁
  have hsatΦ : Φ.SatisfiesList (BC.LftVarConstraint.openFree (αs.map some) C) := by
    have hle : BC.Ctx.Le Γ.toLftCtx Φ :=
      (BC.Ctx.Le.killSet_self Γ.toLftCtx Γ.ghosts).trans BC.Ctx.Le.killSet_freshBelow
    exact fun c hc' => hle.lftLe (hsat c hc')
  simp only [BC.FunDecl.sig] at hK
  obtain ⟨hn, hlenτ, -, hsatSig, -, -⟩ := BC.SharedSubtype.fnPtr_inst hD hK hwτfn' hαlen hsatΦ
  -- the instance `κ⃗' = κ⃗[β⃗ ↦ α⃗]` satisfies the constraints of `f` in `Φ`
  obtain ⟨ρ, hmap, hfix⟩ := BC.exists_rename_list hβ.2.1 (hn.trans hαlen.symm)
  rw [BC.LftOptConstraint.openFree_closeBody_rename hmap hfix,
    BC.FunDecl.instConstraints_substLifetimes] at hsatSig
  set κ' := κs.map (Option.map ρ) with hκ'
  have hκ'len : κ'.length = f_d.binders.lifetimes.length := by
    simp [hκ', hκlen, BC.FunDecl.binders]
  let h : Option Lifetime → Option Lifetime := BC.collapseLft Φ γ
  have hsome : ∀ a, h a = some ((h a).getD γ) := by
    intro a
    rcases BC.CollapseCtx.collapse_cases Φ γ a with ha | ⟨y, ha, -⟩ <;> simp [h, ha]
  refine ⟨κ'.map (fun a => (h a).getD γ), by simp [hκ', hκlen], ?_, ?_, ?_⟩
  · intro α hα
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
    have hl : BC.LftLiveNonempty Θ (h a) := hc.liveNonempty a
    rw [hsome a] at hl
    exact hl
  · simpa using hlenτ.symm
  · intro c hcC
    have hwf := hD.2 f f_d hdecl
    have hbnd : ∀ s ∈ f_d.lifetimes, ∃ b ∈ f_d.binders.lifetimes, b.name = s := fun s hs =>
      ⟨⟨s, .invariant⟩, by simp [BC.FunDecl.binders, hs], rfl⟩
    have hsubst : ∀ s ∈ f_d.lifetimes,
        f_d.lftSubst (κ'.map (fun a => (h a).getD γ)) s = h (f_d.binders.lftArg κ' s) := by
      intro s hs
      rw [BC.FunDecl.lftSubst_eq_lftArg, List.map_map]
      have hfun : (some ∘ fun a => (h a).getD γ) = h := funext fun a => (hsome a).symm
      rw [hfun]
      exact BC.TypeDecl.lftArg_map_of_bound h hκ'len (hbnd s hs)
    obtain ⟨hs, hl⟩ := hwf.validLftCtx c hcC
    rw [hsubst _ hs, hsubst _ hl]
    exact collapse_lftLe_of_killSet hc
      (hsatSig _ (List.mem_map.mpr ⟨c, hcC, rfl⟩))

/-- The facts of the well-formedness of a function pointer used by the pointer call. -/
theorem fnPtr_wellFormed_unpack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : LLBCA.LftCtx}
    {f : String} {τs_v : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs_v τ_fn τ_fn_0).WellFormed D Δ Γ' ∅) :
    ∃ f_d, D.HasFunDecl f f_d ∧ τs_v.length = f_d.typeVars.length ∧
      Pin D Δ Γ' f τs_v τ_fn false ∧ BC.Value.WellFormed D Δ.toBC τ_fn ∧
      (∀ τ ∈ τs_v, BC.Value.WellFormed D Δ.toBC τ) ∧ (∀ τ ∈ τs_v, τ.symbols = ∅) ∧
      (∀ τ ∈ τs_v, τ.AllValidLifetimes Γ') ∧
      (∀ j τ, τs_v[j]? = some τ → f_d.moveClause j = true → τ.isMoveable D Δ.toBC) ∧
      (∀ τ ∈ τs_v, τ.CallableAt (live := BC.LftLiveOpt) D Δ.toBC Γ') := by
  obtain ⟨f_d, hdecl, hlen, n, C₀, τs_fn, τ', -, -, hpin, hwτ, hws, hsym, hval, hmove, -, hcall,
    -, -, -⟩ := h
  exact ⟨f_d, hdecl, hlen, hpin, hwτ, hws, hsym, by simpa using hval, hmove,
    by simpa using hcall⟩

/-- At an instantiation `σ` agreeing with `lγ` on the lifetime parameters, the lifetime
    substitution of `f_d` at `lγ` is `σ` on the parameters. -/
theorem lftSubst_of_inst {f_d : BC.FunDecl} {σ : BC.Subst} {lγ : List Lifetime}
    (hnd : f_d.lifetimes.Nodup)
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α))
    {α : Lifetime} (hα : α ∈ f_d.lifetimes) :
    f_d.lftSubst lγ α = some (σ.applyLft α) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
  have hidx : f_d.lifetimes.findIdx? (fun β => β = f_d.lifetimes[i]) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hi, by simp, fun j hj => ?_⟩
    simpa using fun h => absurd ((hnd.getElem_inj_iff).mp h) (by omega)
  unfold BC.FunDecl.lftSubst
  rw [hidx]
  exact hσ i _ (List.getElem?_eq_getElem hi)

end BorrowCheck.LLBCA.Call

end
