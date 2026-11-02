/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransport — BC judgements derived in the BC
  view `toBC(Γ)` of an LLBC^α lifetime context hold in `Γ.toLftCtx`, in which the
  hidden lifetimes are live, provided the judged types do not mention the hidden
  lifetimes (in their lifetimes `lifetimes_nl`).

  `Γ.toLftCtx` is `toBC(Γ)` with the hidden lifetimes added as live lifetimes, with no
  constraint and not frozen (first point of `hidden_wf`): a weakening *except* on the
  hidden lifetimes (`BC.Ctx.LeExcept`, `LftCtx.HiddenCtxWf.leExcept`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCContext
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.LayoutAvoid
public import BorrowCheck.LLBCA.Proofs.StrongToWeak

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime LftConstraint LftLive LftLe LftDead LftAvoids)

/-- The lifetimes `lifetimes_nl(τ)` of a BC type avoid the set `Z`. Proof-only. -/
def BCAvoids (Z : Finset Lifetime) (τ : BC.Value) : Prop :=
  ∀ z ∈ Z, z ∉ τ.lifetimes

/-- The lifetimes `lifetimes_nl` of every binding of a BC environment avoid `Z`.
    Proof-only. -/
def BCEnvAvoids (Z : Finset Lifetime) (Ω : BC.Env) : Prop :=
  ∀ p ∈ Ω.bindings, BCAvoids Z p.2

theorem bcValue_lifetimes_substSymbols (σ : SymbolId → SymbolId) (v : BC.Value) :
    (v.substSymbols σ).lifetimes = v.lifetimes := by
  have hlist : ∀ τs : List BC.Value,
      (∀ τ ∈ τs, (τ.substSymbols σ).lifetimes = τ.lifetimes) →
      (τs.map (BC.Value.substSymbols σ)).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ =
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih
    rw [List.foldl_map]
    exact List.foldl_ext _ _ _ (fun acc τ hτ => by rw [ih τ hτ])
  induction v using BC.Value.induct with
  | lit => simp only [BC.Value.substSymbols]
  | var => simp only [BC.Value.substSymbols]
  | tuple vs ih => simp only [BC.Value.substSymbols, BC.Value.lifetimes, hlist vs ih]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.substSymbols, BC.Value.lifetimes, ihp, ihc]
  | shrBorrow α v ih => simp only [BC.Value.substSymbols, BC.Value.lifetimes, ih]
  | mutLoan α v ih => simp only [BC.Value.substSymbols, BC.Value.lifetimes, ih]
  | shrLoan α v ih => simp only [BC.Value.substSymbols, BC.Value.lifetimes, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.substSymbols, BC.Value.lifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.substSymbols, BC.Value.lifetimes, ihp, ihc, ihf]
  | box v ih => simp only [BC.Value.substSymbols, BC.Value.lifetimes, ih]
  | adt T αs vs ih => simp only [BC.Value.substSymbols, BC.Value.lifetimes, hlist vs ih]
  | cons T n ts vs iht ihv =>
      simp only [BC.Value.substSymbols, BC.Value.lifetimes, hlist vs ihv]
  | bot v _ => simp only [BC.Value.substSymbols]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.substSymbols, BC.Value.lifetimes, hlist τs ihs, ih]
  | symbolic s l => simp only [BC.Value.substSymbols, BC.Value.lifetimes]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Value.substSymbols, BC.Value.lifetimes, iha, ihb]

/-- Under the simulation invariant, the BC view of the environment does not mention
    a hidden lifetime (third point of `hidden_wf`). -/
theorem Env.SimInvariant.toBC_avoids {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω) (ν : SymbolId → SymbolId) :
    BCEnvAvoids Γ.hidden (Ω.toBCWithSymbols ν) := by
  intro p hp z hz hzl
  have h3 := hi.core.hiddenWf.2.2
  simp only [Env.consAnonList_nil] at h3
  simp only [Env.toBCWithSymbols, Env.toBC, BC.Env.substSymbols] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      simp only [bcValue_lifetimes_substSymbols] at hzl
      have hdisj := h3 x v (Env.mem_bindings_of_mem_curFrame hm)
      have hmem : z ∈ v.toBC.lifetimes ∩ Γ.hidden := Finset.mem_inter.mpr ⟨hzl, hz⟩
      rw [hdisj] at hmem
      exact Finset.notMem_empty z hmem

/-- The BC view of a well-formed environment has well-formed bindings. -/
theorem Env.WellFormedAndLive.toBC_wellFormedL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) :
    ∀ p ∈ Ω.toBC.bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
  have hv := (hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)).toBC
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      exact he ▸ hv

/-- The BC view of a well-formed environment has closed bindings. -/
theorem Env.WellFormedAndLive.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) :
    ∀ p ∈ Ω.toBC.bindings, p.2.Closed := by
  intro p hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hv := ((hw.bindingsWf (b, v) hmem).weak hw.declsWf).toBC_closed
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      exact he ▸ hv

/-- The namespace-renamed BC view of a well-formed environment has well-formed, closed
    bindings. -/
theorem Env.WellFormedAndLive.toBCWithSymbols_wellFormedL {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols σ).bindings, p.2.WellFormedL D Δ.toBC ∧ p.2.Closed := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨(hw.toBC_wellFormedL q hq).substSymbols
      (BC.Value.ClosedIn.toLCv (hw.toBC_closed q hq)) σ,
    BC.Value.ClosedIn.substSymbols σ (hw.toBC_closed q hq)⟩

/-- The capability of a place evaluation does not borrow at a lifetime of `Z`. -/
def CapaAvoids (Z : Finset Lifetime) (k : BC.Capa) : Prop :=
  ∀ β, k = .deref β → β ∉ Z

theorem CapaAvoids.of_ne_deref {Z : Finset Lifetime} {k : BC.Capa}
    (hk : ∀ β, k ≠ .deref β) : CapaAvoids Z k :=
  fun β he => absurd he (hk β)

private theorem lftAvoids_of_capa {Z : Finset Lifetime} {k : BC.Capa} {β : Lifetime}
    (hk : CapaAvoids Z k) (he : k = .deref β) : LftAvoids Z (some β) := by
  intro z hz heq
  cases heq
  exact hk β he hz

private theorem mem_lifetimes_of_getElem? {τs : List BC.Value} {i : Nat} {τ : BC.Value}
    (h : τs[i]? = some τ) {z : Lifetime} (hz : z ∈ τ.lifetimes) :
    z ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
  (mem_foldl_union _ τs ∅ z).mpr (Or.inr ⟨τ, List.mem_of_getElem? h, hz⟩)

/-- **Place evaluation along a weakening except on `Z`**, from a value and a
    capability avoiding `Z`. The accessed value avoids `Z` too. -/
theorem bcAccess_of_leExcept {Z : Finset Lifetime} {Γ₁ Γ₂ : BC.LftCtx}
    (hle : BC.Ctx.LeExcept Z Γ₁ Γ₂) (hlive : ∀ x, LftLive Γ₁ x → LftLive Γ₂ x)
    {τ τ' : BC.Value} {P : List BC.Proj} {k : BC.Capa} {Pi : BC.PathElems}
    (h : BC.Access Γ₁ τ P k τ' Pi) (hτ : BCAvoids Z τ) (hk : CapaAvoids Z k) :
    BC.Access Γ₂ τ P k τ' Pi ∧ BCAvoids Z τ' := by
  induction h with
  | base hP hτ' hPi =>
      subst hτ'
      exact ⟨.base hP rfl hPi, hτ⟩
  | derefBox hv hP hPi _ ih =>
      subst hv
      obtain ⟨ha, hav⟩ := ih (fun z hz hm => hτ z hz (by simpa [BC.Value.lifetimes] using hm)) hk
      exact ⟨.derefBox rfl hP hPi ha, hav⟩
  | derefMutBorrow hv hP hPi hcap _ ih =>
      subst hv
      obtain ⟨ha, hav⟩ := ih (fun z hz hm => hτ z hz (by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hm)) hk
      refine ⟨.derefMutBorrow rfl hP hPi ?_ ha, hav⟩
      rcases hcap with h | h | h | ⟨β, he, hβ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨β, he, hle.lftLe hβ (lftAvoids_of_capa hk he)⟩))
  | derefSharedBorrow hv hP hPi hcap _ ih =>
      subst hv
      obtain ⟨ha, hav⟩ := ih (fun z hz hm => hτ z hz (by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hm)) hk
      refine ⟨.derefSharedBorrow rfl hP hPi ?_ ha, hav⟩
      rcases hcap with h | ⟨β, he, hβ⟩
      · exact Or.inl h
      · exact Or.inr ⟨β, he, hle.lftLe hβ (lftAvoids_of_capa hk he)⟩
  | enterMutableLoan hv hdead hP hPi _ ih =>
      subst hv
      obtain ⟨ha, hav⟩ := ih (fun z hz hm => hτ z hz (by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hm)) hk
      refine ⟨.enterMutableLoan rfl (hle.lftDead hdead ?_) hP hPi ha, hav⟩
      intro z hz he
      subst he
      exact hτ z hz (by
        simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  | enterSharedLoan hv hne hP hPi _ ih =>
      subst hv
      obtain ⟨ha, hav⟩ := ih (fun z hz hm => hτ z hz (by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hm)) hk
      exact ⟨.enterSharedLoan rfl hne hP hPi ha, hav⟩
  | @enterReservedLoan v τ'₀ τ_p τ_c τ_f α β ps P₀ ps' Pi₀ k₀ hv hα hcap hP hPi _ ih =>
      subst hv
      obtain ⟨ha, hav⟩ := ih (fun z hz hm => hτ z hz (by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr hm)))) hk
      have hα₂ : BC.LftLiveNonempty Γ₂ α := by
        cases α with
        | none => exact hα.elim
        | some a => exact hlive a hα
      refine ⟨.enterReservedLoan rfl hα₂ ?_ hP hPi ha, hav⟩
      rcases hcap with h | h | h | ⟨γ, he, hγ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨γ, he, hle.lftLe hγ (lftAvoids_of_capa hk he)⟩))
  | fieldTuple hv hget hP hPi _ ih =>
      subst hv
      obtain ⟨ha, hav⟩ := ih (fun z hz hm => hτ z hz (by
        simp only [BC.Value.lifetimes]
        exact mem_lifetimes_of_getElem? hget hm)) hk
      exact ⟨.fieldTuple rfl hget hP hPi ha, hav⟩
  | fieldCons hv hget hP hPi _ ih =>
      subst hv
      obtain ⟨ha, hav⟩ := ih (fun z hz hm => hτ z hz (by
        simp only [BC.Value.lifetimes]
        exact mem_lifetimes_of_getElem? hget hm)) hk
      exact ⟨.fieldCons rfl hget hP hPi ha, hav⟩

theorem bcEnvAccess_of_leExcept {Z : Finset Lifetime} {Γ₁ Γ₂ : BC.LftCtx}
    (hle : BC.Ctx.LeExcept Z Γ₁ Γ₂) (hlive : ∀ x, LftLive Γ₁ x → LftLive Γ₂ x)
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa} {τ' : BC.Value} {π : BC.Path}
    (h : BC.EnvAccess Γ₁ Ω p k τ' π) (hΩ : BCEnvAvoids Z Ω) (hk : CapaAvoids Z k) :
    BC.EnvAccess Γ₂ Ω p k τ' π ∧ BCAvoids Z τ' := by
  cases h with
  | @base i τ Pi hfind hlook hacc hπ =>
      have hτ : BCAvoids Z τ := by
        obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hlook
        rw [← he]
        exact hΩ b (List.mem_of_getElem? hb)
      obtain ⟨ha, hav⟩ := bcAccess_of_leExcept hle hlive hacc hτ hk
      exact ⟨.base hfind hlook ha hπ, hav⟩

/-! ### Subtyping judgements

The weakening `BC.subtypeBlock_leExcept` requires the judged types to avoid `Z` in
*all* their lifetimes (`allLifetimes`, including bottom annotations and the type
arguments of constructor applications). The BC views of LLBC^α environments only
avoid the hidden lifetimes in `lifetimes_nl` (third point of `hidden_wf`): a bottom
annotation may mention a lifetime that was visible when the value was moved out and
hidden later. `BC.subtypeBlock_leExcept_layout` moves `Z` out of the layout annotations
of well-formed closed types first. -/

/-- Weakening of BC subtyping, shared subtyping and forgettability along a weakening
    except on `Z`, for well-formed closed types avoiding `Z` in `lifetimes_nl`. -/
theorem subtypeBlock_leExcept_nl {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Z : Finset Lifetime} {Γ Γ' : BC.LftCtx}
    (hle : BC.Ctx.LeExcept Z Γ Γ') (hZ : ∀ z ∈ Z, z ∉ Γ.live) :
    (∀ {v₀ v₁ : BC.Value}, BC.SharedSubtype D Δ Γ v₀ v₁ → v₀.WellFormedL D Δ → v₀.Closed →
      BCAvoids Z v₀ → BCAvoids Z v₁ → BC.SharedSubtype D Δ Γ' v₀ v₁) ∧
    (∀ {Α : BC.LftSet} {v₀ v₁ : BC.Value}, BC.Subtype D Δ Γ Α v₀ v₁ →
      v₀.WellFormedL D Δ → v₀.Closed → BCAvoids Z v₀ → BCAvoids Z v₁ →
      (∀ z ∈ Z, z ∉ Α.lifetimes) → BC.Subtype D Δ Γ' Α v₀ v₁) ∧
    (∀ {Α : BC.LftSet} {inside : Bool} {v : BC.Value},
      BC.Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.Closed → BCAvoids Z v →
      (∀ z ∈ Z, z ∉ Α.lifetimes) → BC.Forgettable D Δ Γ' Α inside v) := by
  have hb := BC.subtypeBlock_leExcept_layout (Δ := Δ) hD hle hZ
  exact ⟨fun h hw hc h₀ h₁ => hb.1 h hw hc ((h.closed_iff hD).mp hc) h₀ h₁,
    fun h hw hc h₀ h₁ hΑ => hb.2.1 h hw hc ((h.closed_iff hD).mp hc) h₀ h₁ hΑ,
    fun h hw hc hv hΑ => hb.2.2 h hw hc hv hΑ⟩

theorem LftCtx.HiddenCtxWf.subtype {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : LftCtx} (h : Γ.HiddenCtxWf) {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (hs : BC.Subtype D Δ Γ.toBC Α v₀ v₁) (hw : v₀.WellFormedL D Δ) (hc : v₀.Closed)
    (h₀ : BCAvoids Γ.hidden v₀) (h₁ : BCAvoids Γ.hidden v₁)
    (hΑ : ∀ z ∈ Γ.hidden, z ∉ Α.lifetimes) :
    BC.Subtype D Δ Γ.toLftCtx Α v₀ v₁ :=
  (subtypeBlock_leExcept_nl hD h.leExcept h.hidden_not_toBC_live).2.1 hs hw hc h₀ h₁ hΑ

theorem LftCtx.HiddenCtxWf.sharedSubtype {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : LftCtx} (h : Γ.HiddenCtxWf) {v₀ v₁ : BC.Value}
    (hs : BC.SharedSubtype D Δ Γ.toBC v₀ v₁) (hw : v₀.WellFormedL D Δ) (hc : v₀.Closed)
    (h₀ : BCAvoids Γ.hidden v₀) (h₁ : BCAvoids Γ.hidden v₁) :
    BC.SharedSubtype D Δ Γ.toLftCtx v₀ v₁ :=
  (subtypeBlock_leExcept_nl hD h.leExcept h.hidden_not_toBC_live).1 hs hw hc h₀ h₁

theorem LftCtx.HiddenCtxWf.forgettable {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : LftCtx} (h : Γ.HiddenCtxWf) {Α : BC.LftSet} {inside : Bool}
    {v : BC.Value} (hs : BC.Forgettable D Δ Γ.toBC Α inside v) (hw : v.WellFormedL D Δ)
    (hc : v.Closed) (hv : BCAvoids Γ.hidden v) (hΑ : ∀ z ∈ Γ.hidden, z ∉ Α.lifetimes) :
    BC.Forgettable D Δ Γ.toLftCtx Α inside v :=
  (subtypeBlock_leExcept_nl hD h.leExcept h.hidden_not_toBC_live).2.2 hs hw hc hv hΑ

/-! ### Operand and rvalue evaluation -/

/-- Rvalue evaluation in `toBC(Γ)` is rvalue evaluation in `Γ.toLftCtx` when the
    environment avoids the hidden lifetimes; the result avoids them too. -/
theorem LftCtx.HiddenCtxWf.evalRv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    (h : Γ.HiddenCtxWf) {Ω : BC.Env} {rv : BC.Rvalue} {τ : BC.Value} {Ω' : BC.Env}
    (he : BC.EvalRv D Δ Γ.toBC Ω rv τ Ω') (hΩ : BCEnvAvoids Γ.hidden Ω) :
    BC.EvalRv D Δ Γ.toLftCtx Ω rv τ Ω' ∧ BCEnvAvoids Γ.hidden Ω' ∧
      BCAvoids Γ.hidden τ := by
  -- TODO(selfref): O2 rvalue evaluation along the weakening `toBC(Γ) ≤ Γ` except on the hidden lifetimes: operands by `bcEvalOp_of_leExcept`, places by `bcEnvAccess_of_leExcept`, liveness and orderings of the borrow lifetimes (live in `toBC(Γ)`, hence not hidden), `AllValidLifetimes` by `monoLive`, shared borrows by `subtypeBlock_leExcept_nl`; Rv-FnPtr also needs its opening lifetimes `β⃗`, fresh for `toBC(Γ)`, re-chosen fresh for `Γ.toLftCtx` (renaming as in `SubtypeM.fnPtr_of_leExcept`).
  sorry

theorem LftCtx.HiddenCtxWf.envAccess {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa} {τ' : BC.Value} {π : BC.Path}
    (ha : BC.EnvAccess Γ.toBC Ω p k τ' π) (hΩ : BCEnvAvoids Γ.hidden Ω)
    (hk : CapaAvoids Γ.hidden k) :
    BC.EnvAccess Γ.toLftCtx Ω p k τ' π ∧ BCAvoids Γ.hidden τ' :=
  bcEnvAccess_of_leExcept h.leExcept (fun _ hl => h.live hl) ha hΩ hk

/-! ### Validity and environment subtyping -/

/-- A type whose lifetimes are valid in `toBC(Γ)` does not mention a hidden lifetime. -/
theorem LftCtx.HiddenCtxWf.avoids_of_allValid {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {τ : BC.Value} (hv : BC.Value.AllValidLifetimes Γ.toBC τ) : BCAvoids Γ.hidden τ :=
  fun _ hz hm => h.not_hidden (BC.Value.AllValidLifetimes.live_of_mem τ hv hm) hz

theorem LftCtx.HiddenCtxWf.envAvoids_of_allValid {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {Ω : BC.Env} (hv : BC.Env.AllValidLifetimes Γ.toBC Ω) : BCEnvAvoids Γ.hidden Ω :=
  fun p hp => h.avoids_of_allValid (hv p hp)

theorem LftCtx.HiddenCtxWf.allValid {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {τ : BC.Value} (hv : BC.Value.AllValidLifetimes Γ.toBC τ) :
    BC.Value.AllValidLifetimes Γ.toLftCtx τ :=
  BC.Value.AllValidLifetimes.monoLive (fun _ hl => h.live hl) hv

theorem LftCtx.HiddenCtxWf.envAllValid {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {Ω : BC.Env} (hv : BC.Env.AllValidLifetimes Γ.toBC Ω) :
    BC.Env.AllValidLifetimes Γ.toLftCtx Ω :=
  fun p hp => h.allValid (hv p hp)

theorem LftCtx.HiddenCtxWf.envSubtype {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : LftCtx}
    (h : Γ.HiddenCtxWf) {Ω Ω' : BC.Env} (hs : BC.EnvSubtype D Δ Γ.toBC Ω Ω')
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ ∧ p.2.Closed)
    (hΩ : BCEnvAvoids Γ.hidden Ω) (hΩ' : BCEnvAvoids Γ.hidden Ω') :
    BC.EnvSubtype D Δ Γ.toLftCtx Ω Ω' := by
  unfold BC.EnvSubtype at hs ⊢
  unfold BCEnvAvoids at hΩ hΩ'
  generalize Ω.bindings = ps at hs hΩ hwΩ
  generalize Ω'.bindings = qs at hs hΩ'
  induction hs with
  | nil => exact .nil
  | @cons p q ps qs hpq _ ih =>
      have hwp := hwΩ p (List.mem_cons_self ..)
      exact .cons ⟨hpq.1, h.subtype hD hpq.2 hwp.1 hwp.2 (hΩ p (List.mem_cons_self ..))
          (hΩ' q (List.mem_cons_self ..)) BC.LftSet.lifetimes_empty⟩
        (ih (fun r hr => hΩ r (List.mem_cons_of_mem _ hr))
          (fun r hr => hwΩ r (List.mem_cons_of_mem _ hr))
          (fun r hr => hΩ' r (List.mem_cons_of_mem _ hr)))

/-- A lifetime live in `toBC(Γ)` avoids the hidden lifetimes. -/
theorem LftCtx.HiddenCtxWf.lftAvoids_of_live {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {α : Lifetime} (hα : LftLive Γ.toBC α) : LftAvoids Γ.hidden (some α) := by
  intro z hz he
  cases he
  exact h.not_hidden hα hz

/-- A type whose lifetimes are valid in `Γ.toLftCtx` and avoid the hidden lifetimes has
    valid lifetimes in `toBC(Γ)`. -/
theorem LftCtx.HiddenCtxWf.allValid_toBC {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {τ : BC.Value} (hv : BC.Value.AllValidLifetimes Γ.toLftCtx τ)
    (havoid : BCAvoids Γ.hidden τ) : BC.Value.AllValidLifetimes Γ.toBC τ :=
  hv.mono_on fun α hα hl => h.toBC_live_iff.mpr ⟨hl, fun hz => havoid α hz hα⟩

/-! ### Lifetimes of written and copied values -/

private theorem foldl_lifetimes_set {τs : List BC.Value} {i : Nat} {τ' : BC.Value}
    {z : Lifetime} (hz : z ∈ (τs.set i τ').foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) :
    z ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ ∨ z ∈ τ'.lifetimes := by
  rcases (mem_foldl_union _ _ ∅ z).mp hz with hm | ⟨τ, hτ, hzτ⟩
  · exact absurd hm (Finset.notMem_empty z)
  · rcases List.mem_or_eq_of_mem_set hτ with h | h
    · exact Or.inl ((mem_foldl_union _ _ ∅ z).mpr (Or.inr ⟨τ, h, hzτ⟩))
    · subst h
      exact Or.inr hzτ

/-- Writing only brings in the lifetimes of the written value. -/
theorem bcWrite_lifetimes {τ : BC.Value} {P : BC.PathElems} {τ_n out : BC.Value}
    (h : BC.Write τ P τ_n out) : ∀ z ∈ out.lifetimes, z ∈ τ.lifetimes ∨ z ∈ τ_n.lifetimes := by
  induction h with
  | base hP hout =>
      subst hout
      exact fun z hz => Or.inr hz
  | derefBox hv hP hout _ ih =>
      subst hv hout
      intro z hz
      simp only [BC.Value.lifetimes] at hz ⊢
      exact ih z hz
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hout
      intro z hz
      simp only [BC.Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · rcases ih z h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
  | mutLoan hv hP hout _ ih =>
      subst hv hout
      intro z hz
      simp only [BC.Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with h | h
      · exact Or.inl (Or.inl h)
      · rcases ih z h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
  | derefShrBorrow hv hP hout _ ih =>
      subst hv hout
      intro z hz
      simp only [BC.Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with h | h
      · exact Or.inl (Or.inl h)
      · rcases ih z h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
  | shrLoan hv hP hout _ ih =>
      subst hv hout
      intro z hz
      simp only [BC.Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with h | h
      · exact Or.inl (Or.inl h)
      · rcases ih z h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
  | resLoan hv hP hout _ ih =>
      subst hv hout
      intro z hz
      simp only [BC.Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · rcases ih z h with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inr h')))
        · exact Or.inr h'
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
  | fieldTuple hv hget hP hout _ ih =>
      subst hv hout
      intro z hz
      simp only [BC.Value.lifetimes] at hz ⊢
      rcases foldl_lifetimes_set hz with h | h
      · exact Or.inl h
      · rcases ih z h with h' | h'
        · exact Or.inl ((mem_foldl_union _ _ ∅ z).mpr
            (Or.inr ⟨_, List.mem_of_getElem? hget, h'⟩))
        · exact Or.inr h'
  | fieldCons hv hget hP hout _ ih =>
      subst hv hout
      intro z hz
      simp only [BC.Value.lifetimes] at hz ⊢
      rcases foldl_lifetimes_set hz with h | h
      · exact Or.inl h
      · rcases ih z h with h' | h'
        · exact Or.inl ((mem_foldl_union _ _ ∅ z).mpr
            (Or.inr ⟨_, List.mem_of_getElem? hget, h'⟩))
        · exact Or.inr h'

theorem bcEnvWrite_avoids {Z : Finset Lifetime} {Ω : BC.Env} {π : BC.Path} {τ_n : BC.Value}
    {Ω' : BC.Env} (h : BC.EnvWrite Ω π τ_n Ω') (hΩ : BCEnvAvoids Z Ω)
    (hn : BCAvoids Z τ_n) : BCEnvAvoids Z Ω' := by
  cases h with
  | @base τ τ' hlook hw hΩ' =>
      subst hΩ'
      have hτ : BCAvoids Z τ := by
        obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hlook
        rw [← hqe]
        exact hΩ q (List.mem_of_getElem? hq)
      intro p hp
      unfold BC.Env.update at hp
      split at hp
      · rcases List.mem_or_eq_of_mem_set hp with hm | he
        · exact hΩ p hm
        · subst he
          intro z hz hm
          rcases bcWrite_lifetimes hw z hm with h' | h'
          · exact hτ z hz h'
          · exact hn z hz h'
      · exact hΩ p hp

/-- A copy only keeps lifetimes of the copied value. -/
theorem bcCopy_lifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v v' : BC.Value}
    (h : BC.Copy D Δ v v') : ∀ z ∈ v'.lifetimes, z ∈ v.lifetimes := by
  induction h with
  | lit hv hv' =>
      subst hv hv'
      exact fun z hz => hz
  | var hv hv' _ =>
      subst hv hv'
      exact fun z hz => hz
  | shrBorrow hv hv' =>
      subst hv hv'
      exact fun z hz => hz
  | @tuple v v' τs τs' hv hv' hlen _ ih =>
      subst hv hv'
      intro z hz
      simp only [BC.Value.lifetimes] at hz ⊢
      obtain hm | ⟨τ', hτ', hzτ'⟩ := (mem_foldl_union _ _ ∅ z).mp hz
      · exact absurd hm (Finset.notMem_empty z)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ'
        have hi' : i < τs.length := hlen ▸ hi
        exact (mem_foldl_union _ _ ∅ z).mpr
          (Or.inr ⟨τs[i], List.getElem_mem hi', ih i hi' z hzτ'⟩)
  | shrLoan hv _ ih =>
      subst hv
      intro z hz
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr (ih z hz)
  | symbolic hv hv' =>
      subst hv hv'
      exact fun z hz => hz
  | ifThenElse hv hv' _ _ ih₀ ih₁ =>
      subst hv hv'
      intro z hz
      simp only [BC.Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with h | h
      · exact Or.inl (ih₀ z h)
      · exact Or.inr (ih₁ z h)
  | fnPtr hv hv' =>
      subst hv hv'
      exact fun z hz => hz
  | adt hv hv' =>
      subst hv hv'
      exact fun z hz => hz
  | @cons v v' T n τs υs υs' hv hv' hlen _ ih =>
      subst hv hv'
      intro z hz
      simp only [BC.Value.lifetimes] at hz ⊢
      obtain hm | ⟨υ', hυ', hzυ'⟩ := (mem_foldl_union _ _ ∅ z).mp hz
      · exact absurd hm (Finset.notMem_empty z)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ'
        have hi' : i < υs.length := hlen ▸ hi
        exact (mem_foldl_union _ _ ∅ z).mpr
          (Or.inr ⟨υs[i], List.getElem_mem hi', ih i hi' z hzυ'⟩)

/-- **Operand evaluation along a weakening except on `Z`**, from an environment
    avoiding `Z`. -/
theorem bcEvalOp_of_leExcept {Z : Finset Lifetime} {Γ₁ Γ₂ : BC.LftCtx}
    (hle : BC.Ctx.LeExcept Z Γ₁ Γ₂) (hlive : ∀ x, LftLive Γ₁ x → LftLive Γ₂ x)
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ω : BC.Env} {op : BC.Operand} {τ : BC.Value}
    {Ω' : BC.Env} (h : BC.EvalOp D Δ Γ₁ Ω op τ Ω') (hΩ : BCEnvAvoids Z Ω) :
    BC.EvalOp D Δ Γ₂ Ω op τ Ω' ∧ BCEnvAvoids Z Ω' ∧ BCAvoids Z τ := by
  induction h with
  | move hop hacc hm hw =>
      obtain ⟨hacc', hτ⟩ :=
        bcEnvAccess_of_leExcept hle hlive hacc hΩ (CapaAvoids.of_ne_deref (by simp))
      refine ⟨.move hop hacc' hm hw, bcEnvWrite_avoids hw hΩ ?_, hτ⟩
      intro z _ hz
      simp [BC.Value.lifetimes] at hz
  | copy hop hacc hc hΩ' =>
      subst hΩ'
      obtain ⟨hacc', hτ⟩ :=
        bcEnvAccess_of_leExcept hle hlive hacc hΩ (CapaAvoids.of_ne_deref (by simp))
      exact ⟨.copy hop hacc' hc rfl, hΩ, fun z hz hm => hτ z hz (bcCopy_lifetimes hc z hm)⟩
  | lit hop hτ hΩ' =>
      subst hΩ' hτ
      refine ⟨.lit hop rfl rfl, hΩ, ?_⟩
      intro z _ hz
      simp [BC.Literal.Val.toType, BC.Value.lifetimes] at hz
  | literalValue hop hτ hΩ' =>
      subst hΩ' hτ
      refine ⟨.literalValue hop rfl rfl, hΩ, ?_⟩
      intro z _ hz
      simp [BC.Value.lifetimes] at hz
  | tuple hop hτ henvs h0 hlast htypes _ ih =>
      rename_i ops τs Ωs _
      have hvalid : ∀ i (hi : i < Ωs.length), BCEnvAvoids Z Ωs[i] := by
        intro i
        induction i with
        | zero => intro _; simpa [h0] using hΩ
        | succ i ihi =>
            intro hi
            exact (ih i (by omega) (ihi (by omega))).2.1
      subst hτ
      refine ⟨.tuple hop rfl henvs h0 hlast htypes
        (fun i hi => (ih i hi (hvalid i (by omega))).1), ?_, ?_⟩
      · rw [← hlast]
        exact hvalid _ (by omega)
      · intro z hz hm
        simp only [BC.Value.lifetimes] at hm
        obtain hm | ⟨τ', hτ', hzτ'⟩ := (mem_foldl_union _ _ ∅ z).mp hm
        · exact Finset.notMem_empty z hm
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ'
          have hi' : i < ops.length := htypes ▸ hi
          exact (ih i hi' (hvalid i (by omega))).2.2 z hz hzτ'
  | cons hop hτ hdecl hn hlτ hwτ henvs h0 hlast htypes _ hf hlenf hcompat ih =>
      rename_i ops υs τf Ωs T_d _
      have hvalid : ∀ i (hi : i < Ωs.length), BCEnvAvoids Z Ωs[i] := by
        intro i
        induction i with
        | zero => intro _; simpa [h0] using hΩ
        | succ i ihi =>
            intro hi
            exact (ih i (by omega) (ihi (by omega))).2.1
      subst hτ
      refine ⟨.cons hop rfl hdecl hn hlτ hwτ henvs h0 hlast htypes
        (fun i hi => (ih i hi (hvalid i (by omega))).1) hf hlenf hcompat, ?_, ?_⟩
      · rw [← hlast]
        exact hvalid _ (by omega)
      · intro z hz hm
        simp only [BC.Value.lifetimes] at hm
        obtain hm | ⟨υ, hυ, hzυ⟩ := (mem_foldl_union _ _ ∅ z).mp hm
        · exact Finset.notMem_empty z hm
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
          have hi' : i < ops.length := htypes ▸ hi
          exact (ih i hi' (hvalid i (by omega))).2.2 z hz hzυ

/-- Operand evaluation in `toBC(Γ)` is operand evaluation in `Γ.toLftCtx` when the
    environment avoids the hidden lifetimes; the result avoids them too. -/
theorem LftCtx.HiddenCtxWf.evalOp {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    (h : Γ.HiddenCtxWf) {Ω : BC.Env} {op : BC.Operand} {τ : BC.Value} {Ω' : BC.Env}
    (he : BC.EvalOp D Δ Γ.toBC Ω op τ Ω') (hΩ : BCEnvAvoids Γ.hidden Ω) :
    BC.EvalOp D Δ Γ.toLftCtx Ω op τ Ω' ∧ BCEnvAvoids Γ.hidden Ω' ∧
      BCAvoids Γ.hidden τ :=
  bcEvalOp_of_leExcept h.leExcept (fun _ hl => h.live hl) he hΩ

end BorrowCheck.LLBCA

end
