module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ReturnFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame

/-!
# The kill-step carry across a call

`Eval-Call-Body-Return` changes the frames below the caller only through the callee's body: the
arguments are evaluated in the caller's frame, the callee's frame is pushed above it and popped
after the return, and the result is written in the caller's frame. The carry of the call is the
body's, one frame deeper, the hidden lifetimes of the caller's environment only shrinking around
the body. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A write adds only the hidden lifetimes of the written value. -/
theorem EnvWrite.hidden_mem {Ω Ω' : Env} {π : Path} {w : Value} (h : EnvWrite Ω π w Ω') :
    ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden ∨ a ∈ w.hidden := by
  cases h with
  | base hl hwr hΩ =>
      subst hΩ
      intro a ha
      rcases Env.mem_hidden_update a ha with h | h
      · exact .inl h
      · rcases hwr.hidden_subset a h with h | h
        · exact .inl (Env.mem_hidden_of_lookup hl a h)
        · exact .inr h

/-- Storing a held value at a place, the overwritten value pushed: no new hidden lifetime. -/
theorem EnvWrite.store_hidden_mem {Ω Ω_w : Env} {π : Path} {v old : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π v Ω_w) :
    ∀ a ∈ (Ω_w.pushAnon old).hidden, a ∈ (Env.consAnonList [v] Ω).hidden := by
  intro a ha
  have he : (Ω_w.pushAnon old).hidden = old.hidden ++ Ω_w.hidden := by
    simp [Env.hidden, Env.bindings_pushAnon]
  rw [he, List.mem_append] at ha
  simp only [Env.consAnonList, Env.hidden_consAnon, List.mem_append]
  rcases ha with ha | ha
  · exact .inr (EnvRead.hidden_subset hr a ha)
  · rcases EnvWrite.hidden_mem hw a ha with h | h
    · exact .inr h
    · exact .inl h

private theorem evalFields_hidden {H : List Lifetime} {n : Nat} {vs : List Value}
    {Ωs : List Env} (hlen : vs.length = n) (henvs : Ωs.length = n + 1)
    (hstep : ∀ i (hi : i < n),
      (∀ a ∈ (Env.consAnonList (vs.take i).reverse Ωs[i]).hidden, a ∈ H) →
      ∀ a ∈ (Env.consAnon vs[i] (Env.consAnonList (vs.take i).reverse Ωs[i + 1])).hidden, a ∈ H)
    (hstart : ∀ a ∈ (Ωs[0]'(by omega)).hidden, a ∈ H) :
    ∀ a ∈ (Env.consAnonList vs.reverse (Ωs[n]'(by omega))).hidden, a ∈ H := by
  have hwalk : ∀ i (hi : i ≤ n),
      ∀ a ∈ (Env.consAnonList (vs.take i).reverse (Ωs[i]'(by omega))).hidden, a ∈ H := by
    intro i hi
    induction i with
    | zero => simpa using hstart
    | succ i ih =>
        have hnext := hstep i (by omega) (ih (by omega))
        have htake : (vs.take (i + 1)).reverse = vs[i] :: (vs.take i).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp
        rw [htake]
        exact hnext
  have hlast := hwalk n le_rfl
  have htake : vs.take n = vs := hlen ▸ (List.take_length (l := vs))
  rwa [htake] at hlast

/-- **Operand evaluation adds no hidden lifetime**: a moved value leaves its place, a copy has
    none, and the components of a tuple or constructor come from the environment. -/
theorem EvalOp.hidden_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω') {H : List Lifetime}
    (hΩ : ∀ a ∈ Ω.hidden, a ∈ H) : ∀ a ∈ (Env.consAnon v Ω').hidden, a ∈ H := by
  induction h with
  | move _ hp _ _ hw =>
      intro a ha
      rw [Env.hidden_consAnon] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hΩ a (EnvRead.hidden_subset (place_envRead hp) a ha)
      · rcases EnvWrite.hidden_mem hw a ha with h | h
        · exact hΩ a h
        · simp [Value.hidden] at h
  | copy _ _ hc hout =>
      subst hout
      rw [Env.hidden_consAnon, hc.hidden_nil]
      exact hΩ
  | lit _ hv hout =>
      subst hv hout
      simpa [Env.hidden_consAnon, Value.hidden] using hΩ
  | literalValue _ hv hout =>
      subst hv hout
      simpa [Env.hidden_consAnon, Value.hidden] using hΩ
  | tuple _ hv henvs hfirst hlast hvalues _ ih =>
      subst hv
      have hfields := evalFields_hidden hvalues henvs ih (hfirst ▸ hΩ)
      intro a ha
      rw [Env.hidden_consAnon, List.mem_append] at ha
      apply hfields a
      rw [Env.mem_hidden_consAnonList]
      rcases ha with ha | ha
      · simp only [Value.hidden, Values.mem_hidden] at ha
        obtain ⟨u, hu, hau⟩ := ha
        exact .inl ⟨u, List.mem_reverse.mpr hu, hau⟩
      · exact .inr (hlast ▸ ha)
  | cons _ hv _ _ _ _ henvs hfirst hlast hvalues _ _ _ _ ih =>
      subst hv
      have hfields := evalFields_hidden hvalues henvs ih (hfirst ▸ hΩ)
      intro a ha
      rw [Env.hidden_consAnon, List.mem_append] at ha
      apply hfields a
      rw [Env.mem_hidden_consAnonList]
      rcases ha with ha | ha
      · simp only [Value.hidden, List.nil_append, Values.mem_hidden] at ha
        obtain ⟨u, hu, hau⟩ := ha
        exact .inl ⟨u, List.mem_reverse.mpr hu, hau⟩
      · exact .inr (hlast ▸ ha)

/-- The arguments of a call, evaluated in sequence and held, add no hidden lifetime. -/
theorem EvalOp.chain_hidden_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) :
    ∀ k ≤ ops.length,
      ∀ a ∈ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).hidden, a ∈ Ω.hidden := by
  intro k
  induction k with
  | zero =>
      intro _ a ha
      simpa [h0] using ha
  | succ k ih =>
      intro hk a ha
      have hstep := EvalOp.hidden_mem
        (hchain k (by omega) ops[k] (List.getElem?_eq_getElem (by omega))) (ih (by omega))
      have he : ((List.range (k + 1)).map υs).reverse = υs k :: ((List.range k).map υs).reverse :=
        by simp [List.range_succ]
      rw [he] at ha
      exact hstep a ha

theorem Env.iterate_outFrames_succ (k : Nat) (Ω : Env) :
    Env.outFrames^[k + 1] Ω = Env.outFrames^[k] Ω.outFrames :=
  Function.iterate_succ_apply _ _ _

theorem Env.outFrames_eq_of_afterCurFrame {Ω₁ Ω₂ : Env}
    (h : Ω₁.afterCurFrame = Ω₂.afterCurFrame) : Ω₁.outFrames = Ω₂.outFrames :=
  congrArg (fun E : Env => Env.mk (E.elems.drop 1)) h

theorem Env.iterate_outFrames_substLifetimes (σ : Lifetime → Lifetime) (k : Nat) (Ω : Env) :
    Env.outFrames^[k] (Ω.substLifetimes σ) = (Env.outFrames^[k] Ω).substLifetimes σ := by
  induction k generalizing Ω with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rename_outFrames, ih]

/-- A renaming fixing the live lifetimes of a context fixes the context. -/
theorem BC.LftCtx.substLifetimes_eq_of_live {Γ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (h : ∀ a ∈ Γ.live, σ a = a) : Γ.substLifetimes σ = Γ := by
  apply BC.LftCtx.ext
  · ext a
    simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [h b hb]
      exact hb
    · exact fun ha => ⟨a, ha, h a ha⟩
  · ext a
    simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [h b (Γ.frozenLive hb)]
      exact hb
    · exact fun ha => ⟨a, ha, h a (Γ.frozenLive ha)⟩
  · ext c
    simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    have hfix : ∀ c ∈ Γ.constraints, BC.LftConstraint.substLifetimes σ c = c := by
      intro c hc
      obtain ⟨hs, hl⟩ := Γ.liveValid c hc
      cases c
      simp only [BC.LftConstraint.substLifetimes] at hs hl ⊢
      rw [h _ hs, h _ hl]
    constructor
    · rintro ⟨c', hc', rfl⟩
      rw [hfix c' hc']
      exact hc'
    · exact fun hc => ⟨c, hc, hfix c hc⟩

/-- The substitution of a thawed context is the thawed substitution. -/
theorem BC.LftCtx.substLifetimesTight_thaw (σ : Lifetime → Lifetime) (Ξ : BC.LftCtx)
    [hc : LftSubstCompat σ Ξ.thaw] :
    BC.LftCtx.substLifetimesTight σ Ξ.thaw = (BC.LftCtx.substLifetimes σ Ξ).thaw := by
  rw [BC.LftCtx.substLifetimesTight_eq hc Ξ.thaw.frozenLive]
  apply BorrowCheck.BC.LftCtx.ext
  · rfl
  · simp [BC.LftCtx.thaw, BorrowCheck.BC.LftCtx.substLifetimes]
  · rfl

/-- No tracked lifetime, no obligation. -/
theorem Env.CallerKillSteps.empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Ω : Env} : Env.CallerKillSteps D Δ Γ ∅ X Ω :=
  fun _ _ _ _ _ _ _ _ _ _ hF => absurd hF (Finset.notMem_empty _)

/-- The carried covers of the frames below the current one are carried covers of the frames below
    any deeper frame. -/
theorem Env.RevealPayload.iterate_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (h : Env.RevealPayload D Δ G F Ω) (k : Nat) :
    Env.RevealPayload D Δ G F (Env.outFrames^[k] Ω) := by
  intro x root Q₀ e R y c u hmem
  refine h x root Q₀ e R y c u ?_
  rw [← Function.iterate_succ_apply' Env.outFrames, Function.iterate_succ_apply] at hmem
  exact Env.mem_bindings_of_mem_iterate_outFrames k hmem

/-- **The carry across a substitution of lifetimes compatible with the context** (it identifies
    only equal lifetimes) keeping the hidden lifetimes apart, from `Ξ` to `σ(Ξ)`. A tracked
    borrow (node) comes from a tracked one, or has its initial (hard initial) lifetime in `N`, for
    which the kill-steps (`hnew`) and the covers (`hnewR`) are given. -/
theorem Env.KillCarry.substCompat {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime) [hc : LftSubstCompat σ Ξ.thaw]
    (hsep : LftSubstSep σ Ω.hidden) (N : Finset Lifetime)
    (hpre : ∀ a, a ∉ N → σ a ∈ L → σ a = a)
    (hnew : ∀ k, Env.CallerKillSteps D Δ Ξ.thaw N Ω.hidden (Env.outFrames^[k + 1] Ω))
    (hnewR : ∀ k, Env.RevealPayload D Δ (Ξ.thaw.extend Ω.hidden []) N (Env.outFrames^[k + 1] Ω)) :
    Env.KillCarry D Δ L Ξ Ω (BC.LftCtx.substLifetimes σ Ξ) (Ω.substLifetimes σ) := by
  refine ⟨fun k F hF h => ?_, fun k F hF h => ?_⟩
  swap
  · have hcG : LftSubstCompat σ (Ξ.thaw.extend Ω.hidden []) :=
      LftSubstCompat.extend_sep (fun c hc => absurd hc List.not_mem_nil) hsep
    have hctx : BC.LftCtx.substLifetimesTight σ (Ξ.thaw.extend Ω.hidden []) =
        (BC.LftCtx.substLifetimesTight σ Ξ.thaw).extend (Ω.hidden.map σ) [] :=
      LftSubstCompat.tight_extend_sep (hc := hc) (ηs := Ω.hidden) (C := [])
        (fun c hc => absurd hc List.not_mem_nil) hsep
    have h' := (h.union (hnewR k)).substCompat σ (F := F) (fun a ha => by
      by_cases haN : a ∈ N
      · exact Finset.mem_union_right _ haN
      · refine Finset.mem_union_left _ ?_
        rw [← hpre a haN (hF ha)]
        exact ha)
    rw [hctx, BC.LftCtx.substLifetimesTight_thaw] at h'
    rw [Env.hidden_substLifetimes, Env.iterate_outFrames_substLifetimes]
    exact h'
  have h' := (h.union (hnew k)).substCompat σ hsep (F := F) (fun a ha => by
      by_cases haN : a ∈ N
      · exact Finset.mem_union_right _ haN
      · refine Finset.mem_union_left _ ?_
        rw [← hpre a haN (hF ha)]
        exact ha)
    (fun _ _ => Finset.notMem_empty _)
  rw [BC.LftCtx.substLifetimesTight_thaw] at h'
  rw [Env.hidden_substLifetimes, Env.iterate_outFrames_substLifetimes]
  exact h'

/-- **The carry across an injective renaming fixing the kept lifetimes**
    (Reorg-SubstLifetimes, the normalization of a reveal, Reorg-RenameHidden). -/
theorem Env.KillCarry.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime) (hinj : Function.Injective σ)
    (hfix : ∀ a ∈ L, σ a = a) :
    Env.KillCarry D Δ L Ξ Ω (BC.LftCtx.substLifetimes σ Ξ) (Ω.substLifetimes σ) :=
  have : LftSubstCompat σ Ξ.thaw := LftSubstCompat.of_injective hinj
  Env.KillCarry.substCompat σ (fun _ _ _ he => hinj he) ∅
    (fun _ _ ha => hinj (hfix _ ha)) (fun _ => Env.CallerKillSteps.empty)
    fun _ => Env.RevealPayload.empty

/-- **The carry across a collapse** (Reorg-CollapseLifetimes of `α` onto `β`, `Γ ⊢ α = β`, `α`
    not frozen, neither hidden). The kill-steps and the covers follow the collapse morphism; a
    borrow (a node) becoming tracked had the (hard) initial lifetime `α`, and the step's own
    invariant gives its kill-step (its cover, from `outer_revealed_covered`: the transfer of
    `reports/bc3-hcs-design-v16.md` §5.10). -/
theorem Env.KillCarry.collapse {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γ : BC.LftCtx} {Ω : Env} {σ : Lifetime → Lifetime} {α β : Lifetime} (hmap : σ α = β)
    (heq : BC.LftEq Γ (some α) (some β)) (hnot : α ∉ Γ.frozen) (hfix : ∀ a ≠ α, σ a = a)
    (hαH : α ∉ Ω.hidden) (hβH : β ∉ Ω.hidden) (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.KillCarry D Δ L Γ Ω (BC.LftCtx.substLifetimes σ Γ) (Ω.substLifetimes σ) := by
  have heq' : BC.LftEq Γ.thaw (some α) (some β) :=
    ⟨(BC.Ctx.Le.thaw_self Γ).lftLe heq.1, (BC.Ctx.Le.thaw_self Γ).lftLe heq.2⟩
  have : LftSubstCompat σ Γ.thaw := LftSubstCompat.of_collapse hmap heq' hfix
  obtain ⟨hfixH, hpreH⟩ := collapse_fixesHidden hmap hfix hαH hβH
  refine Env.KillCarry.substCompat σ (fun η hη y he => hpreH η hη y (he.trans (hfixH η hη)))
    {α} (fun a ha _ => hfix a fun he => ha (Finset.mem_singleton.mpr he)) (fun k => ?_)
    fun k => ?_
  · have h := Env.SimInvariant.callerKillSteps_thaw hinv {α} (k + 1)
    rwa [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr hnot)] at h
  · have horc : Env.OuterRevealedCovered D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered
    exact ((horc.revealPayload fun a ha => by
        obtain rfl := Finset.mem_singleton.mp ha
        exact ⟨hnot, hαH⟩).iterate_outFrames (k + 1)).mono
      (BC.Ctx.Le.extend_thaw Γ Ω.hidden) (Finset.Subset.refl _)

/-- **The carry of `Eval-Call-Body-Return`**, from the carry of the body one frame deeper. The
    arguments keep the outer frames and add no hidden lifetime, the callee's entry has the
    caller's environment as outer frames and a context weakening the caller's, the restore of the
    caller's layout keeps the frames below the caller, the output is moved in the callee's frame
    and stored in the caller's, and the callee's context at the return weakens to the caller's
    (`Γ' ≤ freeze(Γ)` and the persistence of the frozen lifetimes): the single transfer of the
    kill-steps from the callee's contexts to the caller's. -/
theorem Env.KillCarry.callBodyReturn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_e Γ_b : BC.LftCtx}
    {Ω Ω_args Ω_e Ω_b₀ Ω_b Ω_r Ω'' : Env} {held : List Value}
    (hargs_out : Ω_args.outFrames = Ω.outFrames)
    (hargs_hid : ∀ a ∈ (Env.consAnonList held Ω_args).hidden, a ∈ Ω.hidden)
    (he_out : Ω_e.outFrames = Ω_args)
    (he_hid : ∀ a ∈ Ω_e.hidden, a ∈ (Env.consAnonList held Ω_args).hidden)
    (hentry : BC.Ctx.Le Γ Γ_e) (he_live : ∀ x ∈ Ω_e.hidden, x ∉ Γ.live)
    (he_live' : ∀ x ∈ Ω_e.hidden, x ∉ Γ_e.live)
    (hbody : Env.KillCarry D Δ Γ.live Γ_e Ω_e Γ_b Ω_b₀)
    (hreturn : BC.Ctx.Le Γ_b Γ)
    (hrest_out : Ω_b.outFrames.afterCurFrame = Ω_b₀.outFrames.afterCurFrame)
    (hrest_hid : Ω_b.hidden = Ω_b₀.hidden)
    (hr_out : Ω_r.outFrames = Ω_b.outFrames)
    (hfin_out : Ω''.outFrames = Ω_r.popFrame.outFrames)
    (hfin_hid : ∀ a ∈ Ω''.hidden, a ∈ Ω_b.hidden)
    (hfin_live : ∀ x ∈ Ω''.hidden, x ∉ Γ_b.live) (hfin_live' : ∀ x ∈ Ω''.hidden, x ∉ Γ.live) :
    Env.KillCarry D Δ Γ.frozen Γ Ω Γ Ω'' := by
  refine ⟨fun k F hF h => ?_, fun k F hF h => ?_⟩
  swap
  · have h_e : Env.RevealPayload D Δ (Γ_e.thaw.extend Ω_e.hidden []) F
        (Env.outFrames^[k + 1 + 1] Ω_e) := by
      rw [Env.iterate_outFrames_succ, he_out, Env.iterate_outFrames_succ, hargs_out]
      rw [Env.iterate_outFrames_succ] at h
      exact h.mono (BC.Ctx.Le.thaw_extend_mono hentry
        (fun a ha => hargs_hid a (he_hid a ha)) he_live he_live') (Finset.Subset.refl _)
    have h_b := hbody.2 (k + 1) F (hF.trans fun _ ha => Γ.frozenLive ha) h_e
    rw [Env.iterate_outFrames_succ, hfin_out, popFrame_outFrames, hr_out,
      Env.outFrames_eq_of_afterCurFrame hrest_out]
    rw [Env.iterate_outFrames_succ, Env.iterate_outFrames_succ] at h_b
    exact h_b.mono (BC.Ctx.Le.thaw_extend_mono hreturn
      (fun a ha => hrest_hid ▸ hfin_hid a ha) hfin_live hfin_live') (Finset.Subset.refl _)
  have h_e : Env.CallerKillSteps D Δ Γ_e.thaw F Ω_e.hidden (Env.outFrames^[k + 1 + 1] Ω_e) := by
    rw [Env.iterate_outFrames_succ, he_out, Env.iterate_outFrames_succ, hargs_out]
    rw [Env.iterate_outFrames_succ] at h
    exact h.mono_ctx (BC.Ctx.Le.thaw_extend_mono hentry (fun a ha => hargs_hid a (he_hid a ha))
      he_live he_live') fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩
  have h_b := hbody.1 (k + 1) F (hF.trans fun _ ha => Γ.frozenLive ha) h_e
  rw [Env.iterate_outFrames_succ, hfin_out, popFrame_outFrames, hr_out,
    Env.outFrames_eq_of_afterCurFrame hrest_out]
  rw [Env.iterate_outFrames_succ, Env.iterate_outFrames_succ] at h_b
  exact h_b.mono_ctx (BC.Ctx.Le.thaw_extend_mono hreturn
    (fun a ha => hrest_hid ▸ hfin_hid a ha) hfin_live hfin_live')
    fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩

end BorrowCheck.LLBCA.Call

end
