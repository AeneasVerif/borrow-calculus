/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransportRv — rvalue evaluation in the BC view
  `toBC(Γ)` of an LLBC^α lifetime context is rvalue evaluation in `Γ.toLftCtx`, in which
  the hidden lifetimes are live, when the environment avoids the hidden lifetimes.

  Rv-FnPtr opens the binder of the pointer at lifetimes `β⃗` fresh for `toBC(Γ)` only: they
  are exchanged with lifetimes `β⃗'` fresh for `Γ.toLftCtx` (`Fresh.exists_swap`), which
  leaves the signature unchanged (`FunDecl.sig_rename_fresh`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransport
public import BorrowCheck.BC.Proofs.SigRename
public import BorrowCheck.BC.Proofs.SubtypingRename
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodySubst

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime LftConstraint LftLive LftLe LftDead LftAvoids)

/-- A lifetime greater than a lifetime live in `toBC(Γ)` is not hidden. -/
private theorem LftCtx.HiddenCtxWf.not_hidden_of_ge {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {α β : Lifetime} (hβ : LftLive Γ.toBC β) (hle : LftLe Γ.toBC (some β) (some α)) :
    α ∉ Γ.hidden := by
  intro hα
  have hd : LftDead Γ.toBC (some α) := .mem fun hl => h.not_hidden hl hα
  exact (hd.leDead hle).not_live hβ

/-- A type accessed in a BC environment with well-formed closed bindings is well formed
    and closed. -/
theorem bcEnvAccess_wellFormedL_closed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Ω : BC.Env} {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormedL D Δ ∧ q.2.Closed)
    (h : BC.EnvAccess Γ Ω p k τ π) : τ.WellFormedL D Δ ∧ τ.Closed := by
  cases h with
  | @base i τ₀ Pi hfind hlook hacc hπ =>
      obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hlook
      have hq := hw b (List.mem_of_getElem? hb)
      rw [he] at hq
      exact ⟨hacc.wellFormed hq.1, hacc.closed hq.2⟩

/-- A free lifetime of the constraints of an instantiated signature is one of its lifetime
    arguments. -/
private theorem FunDecl.sig_constraint_mem (f_d : BC.FunDecl) (γs : List Lifetime)
    (αs : List (Option Lifetime)) (τs : List BC.Value) {n : Nat}
    {C : List BC.LftVarConstraint} {τs' : List BC.Value} {τ' : BC.Value}
    (hshape : f_d.sig γs αs τs = .fnPtr n C τs' τ') {x : Lifetime}
    (hx : x ∈ BC.LftVarConstraint.lifetimes C) : some x ∈ αs := by
  by_contra hα
  simp only [BC.FunDecl.sig, BC.Value.fnPtr.injEq] at hshape
  obtain ⟨-, rfl, -, -⟩ := hshape
  refine BC.LftVarConstraint.not_mem_lifetimes_closeLft_of ?_ hx
  intro hm
  obtain ⟨c, hc, hm⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hm
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨c₁, -, rfl⟩ := List.mem_map.mp hc₀
  have hl : ∀ a, x ∈ BC.LftVar.freeLifetimes (BC.LftVar.ofOpt (f_d.binders.lftArg αs a)) →
      False := by
    intro a hb
    unfold BC.TypeDecl.lftArg at hb
    cases hi : f_d.binders.lifetimes.findIdx? (fun y => y.name = a) with
    | none => simp [hi, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hb
    | some i =>
        simp only [hi] at hb
        cases hαi : αs[i]? with
        | none => simp [hαi, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hb
        | some o =>
            simp only [hαi, Option.getD_some] at hb
            rcases o with _ | o
            · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hb
            · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hb
              exact hα (hb ▸ List.mem_of_getElem? hαi)
  rcases hm with hm | hm
  · exact hl _ hm
  · exact hl _ hm

/-- A lifetime of an instantiated signature (in `lifetimes_nl`) is a lifetime argument or a
    lifetime of a type argument. -/
private theorem FunDecl.sig_lifetimes_mem (f_d : BC.FunDecl) (γs : List Lifetime)
    (αs : List (Option Lifetime)) (τs : List BC.Value) {z : Lifetime}
    (hz : z ∈ (f_d.sig γs αs τs).lifetimes) :
    some z ∈ αs ∨ ∃ v ∈ τs, z ∈ v.lifetimes := by
  have hval : ∀ τ : BC.Value,
      z ∈ ((τ.substDecl f_d.binders (αs.map BC.LftVar.ofOpt) τs).closeBody γs).lifetimes →
      some z ∈ αs ∨ ∃ v ∈ τs, z ∈ v.lifetimes := by
    intro τ hm
    rcases BC.Value.mem_substDecl_lifetimes τ (BC.Value.mem_lifetimes_closeLft γs _ 0 z hm)
      with h | h
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
      exact .inl (BC.LftVar.ofOpt_eq_some_free.mp he ▸ ha)
    · exact .inr h
  simp only [BC.FunDecl.sig, BC.Value.lifetimes, Finset.mem_union] at hz
  rcases hz with (hz | hz) | hz
  · exact .inl (FunDecl.sig_constraint_mem f_d γs αs τs rfl hz)
  · obtain ⟨v, hv, hzv⟩ := (BC.Values.mem_foldl_lifetimes_iff.mp hz).resolve_left
      (Finset.notMem_empty z)
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hv
    exact hval _ hzv
  · exact hval _ hz

/-- An opened lifetime argument is an opening lifetime or a free lifetime argument. -/
private theorem mem_openFreeList {βs : List Lifetime} {αs : List BC.LftVar} {x : Lifetime}
    (h : some x ∈ BC.LftVar.openFreeList (βs.map some) αs) :
    x ∈ βs ∨ x ∈ BC.LftVar.lifetimesOf αs := by
  obtain ⟨α, hα, he⟩ := List.mem_map.mp h
  cases α with
  | free y =>
      simp only [BC.LftVar.openFree, BC.LftVar.openBody, BC.LftVar.openLft,
        BC.LftVar.toFree?, Option.some.injEq] at he
      subst he
      simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
      exact .inr ⟨_, hα, rfl⟩
  | bound b =>
      obtain ⟨d, i⟩ := b
      simp only [BC.LftVar.openFree, BC.LftVar.openBody, BC.LftVar.openLft] at he
      by_cases hd : d = 0
      · simp only [hd, if_true, List.getElem?_map] at he
        cases hb : βs[i]? with
        | none => simp only [hb, Option.map_none, BC.LftVar.toFree?, reduceCtorEq] at he
        | some β =>
            simp only [hb, Option.map_some, BC.LftVar.ofOpt, BC.LftVar.toFree?,
              Option.some.injEq] at he
            subst he
            exact .inl (List.mem_of_getElem? hb)
      · simp only [hd, if_false, BC.LftVar.toFree?, reduceCtorEq] at he

/-- Opening a lifetime variable commutes with a renaming fixing its free lifetime. -/
private theorem openFree_perm {ρ : Lifetime → Lifetime} {βs βs' : List Lifetime}
    (hβ : βs.map ρ = βs') (α : BC.LftVar) (hfree : ∀ x, α = .free x → ρ x = x) :
    (BC.LftVar.openFree (βs.map some) α).map ρ = BC.LftVar.openFree (βs'.map some) α := by
  cases α with
  | free x =>
      simp only [BC.LftVar.openFree, BC.LftVar.openBody, BC.LftVar.openLft, BC.LftVar.toFree?,
        Option.map_some, hfree x rfl]
  | bound b =>
      obtain ⟨d, i⟩ := b
      subst hβ
      simp only [BC.LftVar.openFree, BC.LftVar.openBody, BC.LftVar.openLft]
      by_cases hd : d = 0
      · simp only [hd, if_true, List.getElem?_map]
        cases βs[i]? with
        | none => rfl
        | some β => rfl
      · simp only [hd, if_false, BC.LftVar.toFree?, Option.map_none]

/-- **Rv-FnPtr along `toBC(Γ) ≤ Γ`.** The lifetimes `β⃗` opening the pointer type are fresh
    for `toBC(Γ)` only; they are exchanged with lifetimes `β⃗'` fresh for `Γ.toLftCtx`. -/
theorem LftCtx.HiddenCtxWf.evalRv_fnPtr {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    (h : Γ.HiddenCtxWf) (hD : D.WellFormed) {Ω : BC.Env} {f : String} {f_d : BC.FunDecl}
    {n : Nat} {αs : List BC.LftVar} {τs : List BC.Value} {βs : List Lifetime}
    {τ_fn : BC.Value} {C : List BC.LftVarConstraint} {τs' : List BC.Value} {τ' : BC.Value}
    (hf : D.HasFunDecl f f_d) (hlα : αs.length = f_d.lifetimes.length)
    (hlτ : τs.length = f_d.typeVars.length)
    (hfr : BC.Fresh n βs (Γ.toBC.lifetimes ∪ BC.LftVar.lifetimesOf αs ∪
      BC.Values.allLifetimes τs))
    (hsig : τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) αs) τs)
    (hshape : τ_fn = .fnPtr n C τs' τ')
    (hαs : ∀ α ∈ αs, BC.LftLiveNonempty (Γ.toBC.addLives βs)
      (BC.LftVar.openFree (βs.map some) α))
    (hτl : ∀ τ_j ∈ τs, BC.Value.AllLiveLifetimes Γ.toBC τ_j)
    (hτw : ∀ τ_j ∈ τs, BC.Value.WellFormed D Δ τ_j)
    (hmv : ∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true → τ_j.isMoveable D Δ)
    (hcp : ∀ j τ_j, τs[j]? = some τ_j → f_d.copyClause j = true → BC.Copyable D Δ τ_j)
    (hfg : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      BC.Forgettable D Δ (Γ.toBC.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) ∅
        false τ_j)
    (hsym : ∀ τ_j ∈ τs, τ_j.symbols = ∅) :
    BC.EvalRv D Δ Γ.toLftCtx Ω (.fnPtr f n αs τs) τ_fn Ω ∧ BCAvoids Γ.hidden τ_fn := by
  set X := Γ.toBC.lifetimes ∪ BC.LftVar.lifetimesOf αs ∪ BC.Values.allLifetimes τs with hX
  obtain ⟨βs', ρ, hfr', hmap, hfixX, hβ'X, hfix⟩ := BC.Fresh.exists_swap
    (Y := Γ.toLftCtx.lifetimes ∪ BC.LftVar.lifetimesOf αs ∪ BC.Values.allLifetimes τs ∪
      βs.toFinset) hfr
  have hlivemem : ∀ {K : BC.LftCtx} {x : Lifetime}, x ∈ K.live → x ∈ K.lifetimes :=
    fun {K} {x} hx => K.live_sub_lifetimes x hx
  -- the free lifetime arguments are live in `toBC(Γ)`
  have hαfree : ∀ x ∈ BC.LftVar.lifetimesOf αs, LftLive Γ.toBC x := by
    intro x hx
    simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap] at hx
    obtain ⟨α, hα, he⟩ := hx
    cases α with
    | free y =>
        simp only [BC.LftVar.toFree?, Option.some.injEq] at he
        subst he
        have h0 := hαs _ hα
        simp only [BC.LftVar.openFree, BC.LftVar.openBody, BC.LftVar.openLft,
          BC.LftVar.toFree?, BC.LftLiveNonempty] at h0
        rcases BC.LftLive.addLives_iff.mp h0 with hl | hl
        · exact hl
        · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
                exact ⟨_, hα, rfl⟩))) (hfr.not_mem hl)
    | bound b => simp [BC.LftVar.toFree?] at he
  have hτX : ∀ v ∈ τs, ∀ x ∈ v.allLifetimes, x ∈ X := fun v hv x hx =>
    Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes hv hx)
  have hτfix : ∀ v ∈ τs, v.substLifetimes ρ = v := fun v hv =>
    BC.Value.substLifetimes_eq_self (fun x hx => hfixX x (hτX v hv x hx))
  have hsig₀ : τ_fn = f_d.sig βs (BC.LftVar.openFreeList (βs.map some) αs) τs :=
    hsig.trans (hf.fnSig_eq _ _ _)
  have hsigX : ∀ x ∈ τ_fn.allLifetimes, x ∈ X := by
    intro x hx
    rw [hsig₀] at hx
    by_contra hxX
    by_cases hxβ : x ∈ βs
    · exact BC.FunDecl.not_mem_allLifetimes_sig f_d βs _ τs (Or.inl hxβ) hx
    · refine BC.FunDecl.not_mem_allLifetimes_sig f_d βs _ τs (Or.inr ⟨fun hmem => ?_,
        fun v hv hxv => hxX (hτX v hv x hxv)⟩) hx
      exact hxX (Finset.mem_union_left _ (Finset.mem_union_right _
        ((mem_openFreeList hmem).resolve_left hxβ)))
  -- the re-opened signature
  have hopen : (BC.LftVar.openFreeList (βs.map some) αs).map (Option.map ρ) =
      BC.LftVar.openFreeList (βs'.map some) αs := by
    simp only [BC.LftVar.openFreeList, List.map_map]
    refine List.map_congr_left (fun α hα => ?_)
    refine openFree_perm hmap α (fun x hx => hfixX x ?_)
    subst hx
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
    exact ⟨_, hα, rfl⟩
  have hsig' : τ_fn = f_d.sig βs' (BC.LftVar.openFreeList (βs'.map some) αs) τs := by
    rw [hsig₀, ← hopen]
    refine (BC.FunDecl.sig_rename_fresh f_d ρ hmap hfix ?_ ?_ ?_).symm
    · intro x hx hmem
      rcases mem_openFreeList hmem with hxβ | hxα
      · exact hfr'.not_mem hx (Finset.mem_union_right _ (List.mem_toFinset.mpr hxβ))
      · exact hβ'X x hx (Finset.mem_union_left _ (Finset.mem_union_right _ hxα))
    · intro x hx v hv hm
      exact hβ'X x hx (hτX v hv x hm)
    · intro x hx v hv hm
      exact hfr.not_mem hx (hτX v hv x hm)
  -- the hidden lifetimes
  have hhidΓ : ∀ z ∈ Γ.hidden, z ∈ Γ.toLftCtx.lifetimes := fun z hz =>
    hlivemem (h.1 hz)
  have hβ'Z : ∀ β ∈ βs', β ∉ Γ.hidden := fun β hβ hz =>
    hfr'.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (hhidΓ β hz))))
  have hargZ : ∀ x, some x ∈ BC.LftVar.openFreeList (βs'.map some) αs → x ∉ Γ.hidden := by
    intro x hx
    rcases mem_openFreeList hx with hxβ | hxα
    · exact hβ'Z x hxβ
    · exact h.not_hidden (hαfree x hxα)
  have hτZ : ∀ v ∈ τs, BCAvoids Γ.hidden v := fun v hv z hz hm =>
    h.not_hidden (BC.Value.lifetimes_allLive (hτl v hv).allValid z hm) hz
  have hfnZ : BCAvoids Γ.hidden τ_fn := by
    intro z hz hm
    rw [hsig'] at hm
    rcases FunDecl.sig_lifetimes_mem f_d _ _ τs hm with hzα | ⟨v, hv, hzv⟩
    · exact hargZ z hzα hz
    · exact hτZ v hv z hz hzv
  have hCZ : ∀ x ∈ BC.LftVarConstraint.lifetimes C, x ∉ Γ.hidden := by
    intro x hx
    rw [hsig'] at hshape
    exact hargZ x (FunDecl.sig_constraint_mem f_d _ _ τs hshape hx)
  have hτ_fnX : ∀ x ∈ BC.LftVarConstraint.lifetimes C, ρ x = x := by
    intro x hx
    rw [hshape] at hsigX
    exact hfixX x (hsigX x (BC.Value.allLifetimes_fnPtr_components.1 x hx))
  have hΓfix : ∀ x ∈ Γ.toBC.lifetimes, ρ x = x := fun x hx =>
    hfixX x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  -- the forget clauses, renamed to `β⃗'` and weakened to `Γ.toLftCtx`
  have hle : BC.Ctx.LeExcept Γ.hidden
      (Γ.toBC.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C))
      (Γ.toLftCtx.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C)) := by
    refine h.leExcept.extend (fun β hβ hl => hβ'X β hβ
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hlivemem hl)))) ?_
    intro c hc
    obtain ⟨hs, hl⟩ := BC.LftVarConstraint.openFree_endpoints hc
    refine ⟨fun z hz he => ?_, fun z hz he => ?_⟩
    · rcases hs z he with hzβ | hzC
      · exact hβ'Z z hzβ hz
      · exact hCZ z hzC hz
    · rcases hl z he with hzβ | hzC
      · exact hβ'Z z hzβ hz
      · exact hCZ z hzC hz
  have hZlive : ∀ z ∈ Γ.hidden,
      z ∉ (Γ.toBC.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C)).live := by
    intro z hz hl
    have hd := (BC.Ctx.Le.addLives_extend Γ.toBC βs'
      (BC.LftVarConstraint.openFree (βs'.map some) C)).2 z (fun hl' => by
        rcases BC.LftLive.addLives_iff.mp hl' with hl' | hl'
        · exact h.not_hidden hl' hz
        · exact hβ'Z z hl' hz)
    exact hd.not_live hl
  have hfg' : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      BC.Forgettable D Δ (Γ.toLftCtx.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C))
        ∅ false τ_j := by
    intro j τ_j hj hfj
    have hmem := List.mem_of_getElem? hj
    have h1 := (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ)).2.2 (hfg j τ_j hj hfj)
      (σ := ρ)
    rw [BC.LftCtx.extend_substLifetimesR, BC.LftCtx.substLifetimes_eq_self ρ hΓfix,
      BC.LftVarConstraint.substLifetimes_openFree, hmap,
      BC.LftVarConstraint.substLifetimes_eq_self hτ_fnX, Finset.image_empty,
      hτfix τ_j hmem] at h1
    exact (BC.subtypeBlock_leExcept_layout hD hle hZlive).2.2 h1 (hτw τ_j hmem).toL
      ((hτw τ_j hmem).closed) (hτZ τ_j hmem) BC.LftSet.lifetimes_empty
  refine ⟨.fnPtr rfl hf hlα hlτ ?_ (hsig'.trans (hf.fnSig_eq _ _ _).symm) hshape ?_ rfl ?_ hτw
    hmv hcp hfg' hsym rfl rfl, hfnZ⟩
  · refine hfr'.mono (fun x hx => ?_)
    simp only [Finset.mem_union] at hx ⊢
    tauto
  · intro α hα
    rw [← openFree_perm hmap α (fun x hx => hfixX x ?_)]
    · have h0 := hαs α hα
      generalize BC.LftVar.openFree (βs.map some) α = a at h0 ⊢
      rcases a with _ | y
      · exact h0.elim
      · simp only [Option.map_some, BC.LftLiveNonempty] at h0 ⊢
        rcases BC.LftLive.addLives_iff.mp h0 with hy | hy
        · rw [hΓfix y (hlivemem hy)]
          exact BC.LftLive.addLives_iff.mpr (.inl (h.live hy))
        · refine BC.LftLive.addLives_iff.mpr (.inr ?_)
          rw [← hmap]
          exact List.mem_map_of_mem hy
    · subst hx
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
      exact ⟨_, hα, rfl⟩
  · intro τ_j hτj
    exact BC.Value.AllLiveLifetimes.mono (fun _ hl => h.live hl) (hτl τ_j hτj)

/-- Rvalue evaluation in `toBC(Γ)` is rvalue evaluation in `Γ.toLftCtx` when the
    environment avoids the hidden lifetimes; the result avoids them too. -/
theorem LftCtx.HiddenCtxWf.evalRv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    (h : Γ.HiddenCtxWf) (hD : D.WellFormed) {Ω : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
    {Ω' : BC.Env} (he : BC.EvalRv D Δ Γ.toBC Ω rv τ Ω') (hΩ : BCEnvAvoids Γ.hidden Ω)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ ∧ p.2.Closed) :
    BC.EvalRv D Δ Γ.toLftCtx Ω rv τ Ω' ∧ BCEnvAvoids Γ.hidden Ω' ∧
      BCAvoids Γ.hidden τ := by
  have hlive : ∀ x, LftLive Γ.toBC x → LftLive Γ.toLftCtx x := fun _ hl => h.live hl
  cases he with
  | op hrv hop =>
      obtain ⟨hop', hΩ', hτ⟩ := h.evalOp hop hΩ
      exact ⟨.op hrv hop', hΩ', hτ⟩
  | mutBorrow hrv hacc hcompat hvalid hβ hge hw hτ =>
      obtain ⟨hacc', hτc⟩ := h.envAccess hacc hΩ (CapaAvoids.of_ne_deref (by simp))
      have hτp := h.avoids_of_allValid hvalid
      have hα := h.not_hidden_of_ge hβ hge
      have hβZ := h.not_hidden hβ
      refine ⟨.mutBorrow hrv hacc' hcompat (h.allValid hvalid) (hlive _ hβ)
        (h.lftLe hge (h.lftAvoids_of_live hβ)) hw hτ, bcEnvWrite_avoids hw hΩ ?_, ?_⟩
      · intro z hz hm
        simp only [BC.Value.lifetimes, BC.LftVar.freeLifetimes_free, Finset.singleton_union,
          Finset.mem_insert] at hm
        rcases hm with rfl | hm
        · exact hα hz
        · exact hτp z hz hm
      · subst hτ
        intro z hz hm
        simp only [BC.Value.lifetimes, BC.LftVar.freeLifetimes_free, Finset.singleton_union,
          Finset.insert_union, Finset.mem_insert, Finset.mem_union] at hm
        rcases hm with rfl | hm | hm
        · exact hβZ hz
        · exact hτp z hz hm
        · exact hτc z hz hm
  | resBorrow hrv hτ hacc hα hβ hle hc₁ hc₂ hv₁ hv₂ hw =>
      obtain ⟨hacc', hτc⟩ := h.envAccess hacc hΩ (CapaAvoids.of_ne_deref (by simp))
      have hτp := h.avoids_of_allValid hv₁
      have hτf := h.avoids_of_allValid hv₂
      have hαZ := h.not_hidden hα
      have hβZ := h.not_hidden hβ
      refine ⟨.resBorrow hrv hτ hacc' (hlive _ hα) (hlive _ hβ)
        (h.lftLe hle (h.lftAvoids_of_live hα)) hc₁ hc₂ (h.allValid hv₁) (h.allValid hv₂) hw,
        bcEnvWrite_avoids hw hΩ ?_, ?_⟩
      · intro z hz hm
        simp only [BC.Value.lifetimes, BC.LftVar.freeLifetimes_free, Finset.singleton_union,
          Finset.insert_union, Finset.union_assoc, Finset.union_singleton,
          Finset.mem_insert, Finset.mem_union] at hm
        rcases hm with hm | hm | hm | hm | hm
        · exact hβZ (hm ▸ hz)
        · exact hαZ (hm ▸ hz)
        · exact hτp z hz hm
        · exact hτc z hz hm
        · exact hτf z hz hm
      · subst hτ
        intro z hz hm
        simp only [BC.Value.lifetimes, BC.LftVar.freeLifetimes_free, Finset.singleton_union,
          Finset.insert_union, Finset.union_singleton, Finset.mem_insert, Finset.mem_union] at hm
        rcases hm with hm | hm | hm | hm
        · exact hβZ (hm ▸ hz)
        · exact hαZ (hm ▸ hz)
        · exact hτp z hz hm
        · exact hτf z hz hm
  | shrBorrowFresh hrv hacc hβ hge hsub hvalid hw hτ =>
      obtain ⟨hacc', hτa⟩ := h.envAccess hacc hΩ (CapaAvoids.of_ne_deref (by simp))
      have hτc := h.avoids_of_allValid hvalid
      have hα := h.not_hidden_of_ge hβ hge
      have hβZ := h.not_hidden hβ
      have hwa : _ ∧ _ := bcEnvAccess_wellFormedL_closed hwΩ hacc
      refine ⟨.shrBorrowFresh hrv hacc' (hlive _ hβ) (h.lftLe hge (h.lftAvoids_of_live hβ))
        (h.sharedSubtype hD hsub hwa.1 hwa.2 hτa hτc) (h.allValid hvalid) hw hτ,
        bcEnvWrite_avoids hw hΩ ?_, ?_⟩
      · intro z hz hm
        simp only [BC.Value.lifetimes, BC.LftVar.freeLifetimes_free, Finset.singleton_union,
          Finset.mem_insert] at hm
        rcases hm with rfl | hm
        · exact hα hz
        · exact hτa z hz hm
      · subst hτ
        intro z hz hm
        simp only [BC.Value.lifetimes, BC.LftVar.freeLifetimes_free, Finset.singleton_union,
          Finset.mem_insert] at hm
        rcases hm with rfl | hm
        · exact hβZ hz
        · exact hτc z hz hm
  | shrBorrowBorrow hrv hacc hβ hge hacc' hsub hvalid hτ hΩ' =>
      obtain ⟨hacc₁, hsb⟩ := h.envAccess hacc hΩ (CapaAvoids.of_ne_deref (by simp))
      have hτl : BCAvoids Γ.hidden _ := fun z hz hm => hsb z hz (by
        simp only [BC.Value.lifetimes, BC.LftVar.freeLifetimes_free, Finset.singleton_union,
          Finset.mem_insert]
        exact Or.inr hm)
      have hwa := bcEnvAccess_wellFormedL_closed hwΩ hacc
      have hwl := (BC.Value.WellFormedL.shrBorrow_iff.mp hwa.1)
      obtain ⟨hacc₂, hτa⟩ := bcAccess_of_leExcept h.leExcept hlive hacc' hτl
        (fun β' he => by cases he; exact h.not_hidden hβ)
      have hτc := h.avoids_of_allValid hvalid
      have hβZ := h.not_hidden hβ
      refine ⟨.shrBorrowBorrow hrv hacc₁ (hlive _ hβ) (h.lftLe hge (h.lftAvoids_of_live hβ)) hacc₂
        (h.sharedSubtype hD hsub (hacc'.wellFormed hwl) (hacc'.closed hwa.2.2) hτa hτc)
        (h.allValid hvalid) hτ hΩ', hΩ' ▸ hΩ, ?_⟩
      subst hτ
      intro z hz hm
      simp only [BC.Value.lifetimes, BC.LftVar.freeLifetimes_free, Finset.singleton_union,
        Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact hβZ hz
      · exact hτc z hz hm
  | shrBorrowLoan hrv hacc hβ hge hacc' hsub hvalid hτ hΩ' =>
      obtain ⟨hacc₁, hsb⟩ := h.envAccess hacc hΩ (CapaAvoids.of_ne_deref (by simp))
      have hτl : BCAvoids Γ.hidden _ := fun z hz hm => hsb z hz (by
        simp only [BC.Value.lifetimes, BC.LftVar.freeLifetimes_free, Finset.singleton_union,
          Finset.mem_insert]
        exact Or.inr hm)
      have hwa := bcEnvAccess_wellFormedL_closed hwΩ hacc
      have hwl := (BC.Value.WellFormedL.shrLoan_iff.mp hwa.1)
      obtain ⟨hacc₂, hτa⟩ := bcAccess_of_leExcept h.leExcept hlive hacc' hτl
        (fun β' he => by cases he; exact h.not_hidden hβ)
      have hτc := h.avoids_of_allValid hvalid
      have hβZ := h.not_hidden hβ
      refine ⟨.shrBorrowLoan hrv hacc₁ (hlive _ hβ) (h.lftLe hge (h.lftAvoids_of_live hβ)) hacc₂
        (h.sharedSubtype hD hsub (hacc'.wellFormed hwl) (hacc'.closed hwa.2.2) hτa hτc)
        (h.allValid hvalid) hτ hΩ', hΩ' ▸ hΩ, ?_⟩
      subst hτ
      intro z hz hm
      simp only [BC.Value.lifetimes, BC.LftVar.freeLifetimes_free, Finset.singleton_union,
        Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact hβZ hz
      · exact hτc z hz hm
  | boolNot hrv hop hτ =>
      obtain ⟨hop', hΩ', -⟩ := h.evalOp hop hΩ
      refine ⟨.boolNot hrv hop' hτ, hΩ', ?_⟩
      subst hτ
      intro z _ hm
      simp only [BC.Value.lifetimes, Finset.notMem_empty] at hm
  | binOpArith hrv hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hΩ₁, -⟩ := h.evalOp hop₁ hΩ
      obtain ⟨hop₂', hΩ', -⟩ := h.evalOp hop₂ hΩ₁
      refine ⟨.binOpArith hrv hop₁' hop₂' hτ, hΩ', ?_⟩
      subst hτ
      intro z _ hm
      simp only [BC.Value.lifetimes, Finset.notMem_empty] at hm
  | binOpCmp hrv hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hΩ₁, -⟩ := h.evalOp hop₁ hΩ
      obtain ⟨hop₂', hΩ', -⟩ := h.evalOp hop₂ hΩ₁
      refine ⟨.binOpCmp hrv hop₁' hop₂' hτ, hΩ', ?_⟩
      subst hτ
      intro z _ hm
      simp only [BC.Value.lifetimes, Finset.notMem_empty] at hm
  | binOpBoolCmp hrv hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hΩ₁, -⟩ := h.evalOp hop₁ hΩ
      obtain ⟨hop₂', hΩ', -⟩ := h.evalOp hop₂ hΩ₁
      refine ⟨.binOpBoolCmp hrv hop₁' hop₂' hτ, hΩ', ?_⟩
      subst hτ
      intro z _ hm
      simp only [BC.Value.lifetimes, Finset.notMem_empty] at hm
  | intNot hrv hop hτ =>
      obtain ⟨hop', hΩ', -⟩ := h.evalOp hop hΩ
      refine ⟨.intNot hrv hop' hτ, hΩ', ?_⟩
      subst hτ
      intro z _ hm
      simp only [BC.Value.lifetimes, Finset.notMem_empty] at hm
  | intNeg hrv hop hs hτ =>
      obtain ⟨hop', hΩ', -⟩ := h.evalOp hop hΩ
      refine ⟨.intNeg hrv hop' hs hτ, hΩ', ?_⟩
      subst hτ
      intro z _ hm
      simp only [BC.Value.lifetimes, Finset.notMem_empty] at hm
  | binOpBit hrv hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hΩ₁, -⟩ := h.evalOp hop₁ hΩ
      obtain ⟨hop₂', hΩ', -⟩ := h.evalOp hop₂ hΩ₁
      refine ⟨.binOpBit hrv hop₁' hop₂' hτ, hΩ', ?_⟩
      subst hτ
      intro z _ hm
      simp only [BC.Value.lifetimes, Finset.notMem_empty] at hm
  | binOpBoolBit hrv hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hΩ₁, -⟩ := h.evalOp hop₁ hΩ
      obtain ⟨hop₂', hΩ', -⟩ := h.evalOp hop₂ hΩ₁
      refine ⟨.binOpBoolBit hrv hop₁' hop₂' hτ, hΩ', ?_⟩
      subst hτ
      intro z _ hm
      simp only [BC.Value.lifetimes, Finset.notMem_empty] at hm
  | binOpShift hrv hop₁ hop₂ hτ =>
      obtain ⟨hop₁', hΩ₁, -⟩ := h.evalOp hop₁ hΩ
      obtain ⟨hop₂', hΩ', -⟩ := h.evalOp hop₂ hΩ₁
      refine ⟨.binOpShift hrv hop₁' hop₂' hτ, hΩ', ?_⟩
      subst hτ
      intro z _ hm
      simp only [BC.Value.lifetimes, Finset.notMem_empty] at hm
  | intCast hrv hop hτ =>
      obtain ⟨hop', hΩ', -⟩ := h.evalOp hop hΩ
      refine ⟨.intCast hrv hop' hτ, hΩ', ?_⟩
      subst hτ
      intro z _ hm
      simp only [BC.Value.lifetimes, Finset.notMem_empty] at hm
  | boolCast hrv hop hτ =>
      obtain ⟨hop', hΩ', -⟩ := h.evalOp hop hΩ
      refine ⟨.boolCast hrv hop' hτ, hΩ', ?_⟩
      subst hτ
      intro z _ hm
      simp only [BC.Value.lifetimes, Finset.notMem_empty] at hm
  | new hrv hop hτ =>
      obtain ⟨hop', hΩ', hτi⟩ := h.evalOp hop hΩ
      refine ⟨.new hrv hop' hτ, hΩ', ?_⟩
      subst hτ
      intro z hz hm
      simp only [BC.Value.lifetimes] at hm
      exact hτi z hz hm
  | fnPtr hrv hf hlα hlτ hfr hsig hshape hαs hΓ' hτl hτw hmv hcp hfg hsym hτ hΩ' =>
      subst hrv hτ hΩ' hΓ'
      obtain ⟨he, hav⟩ :=
        h.evalRv_fnPtr hD hf hlα hlτ hfr hsig hshape hαs hτl hτw hmv hcp hfg hsym
      exact ⟨he, hΩ, hav⟩

end BorrowCheck.LLBCA
