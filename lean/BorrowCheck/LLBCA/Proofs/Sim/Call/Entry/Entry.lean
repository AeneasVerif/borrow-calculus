module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryRoots
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Frame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem input_values (inputs : List (String × BC.Value)) (values : Nat → Value) :
    inputs.zipIdx.map (fun q => values q.2) = (List.range inputs.length).map values := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp

theorem callee_entry_values (f_d : BC.FunDecl) (σ : BC.Subst)
    (values : Nat → Value) (Ω : Env) :
    ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings.map Prod.snd =
      (f_d.locals.map (fun p => Value.bot none (p.2.subst σ))).reverse ++
      (((List.range f_d.inputs.length).map values).reverse ++
        Value.bot none (f_d.output.subst σ) :: Ω.bindings.map Prod.snd) := by
  simp [FunDecl.envCall, Env.pushCallFrame, Env.bindings, List.filterMap_map,
    List.map_reverse, List.map_map, Function.comp_def, input_values]

private theorem entry_forall {P : Value → Prop} {locals args rest : List Value} {out : Value}
    (hs : ∀ v ∈ args ++ rest, P v) (hl : ∀ v ∈ locals, P v) (ho : P out) :
    ∀ v ∈ locals ++ (args ++ out :: rest), P v := by
  intro v hv
  simp only [List.mem_append, List.mem_cons] at hv
  rcases hv with hlv | hav | rfl | hrv
  · exact hl v hlv
  · exact hs v (List.mem_append_left _ hav)
  · exact ho
  · exact hs v (List.mem_append_right _ hrv)

/-- Direct callee framing from the full held-argument invariant. Every
    supplied argument enters once, all caller values remain, and the new
    local/output bottoms keep their actual substituted types. No ending
    prefix or Endable premise is needed. -/
theorem callee_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ
      ((List.range f_d.inputs.length).map values).reverse Ω)
    (htypes : ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      (τ.subst σ).WellFormed D Δ.toBC)
    (hargsBC : ∀ k < f_d.inputs.length, (values k).toBC.AllValidLifetimes Γ)
    (hheld : Env.HeldPinned Γ ((List.range f_d.inputs.length).map values).reverse Ω) :
    Env.SimInvariant D Δ Γ.freeze []
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) := by
  let args := ((List.range f_d.inputs.length).map values).reverse
  let locals := (f_d.locals.map (fun p => Value.bot none (p.2.subst σ))).reverse
  let out := Value.bot none (f_d.output.subst σ)
  let source := Env.consAnonList args Ω
  let target := (FunDecl.envCall f_d σ values).pushCallFrame Ω
  have hsource : source.bindings.map Prod.snd = args ++ Ω.bindings.map Prod.snd := by
    simp [source, Env.bindings_consAnonList, List.map_map]
  have htarget : target.bindings.map Prod.snd =
      locals ++ (args ++ out :: Ω.bindings.map Prod.snd) :=
    callee_entry_values f_d σ values Ω
  have hhidden : ∀ Ω' : Env, Ω'.hidden = (Ω'.bindings.map Prod.snd).flatMap Value.hidden := by
    intro Ω'
    simp only [Env.hidden, List.flatMap_map]
  have hhidT : target.hidden = source.hidden := by
    rw [hhidden target, hhidden source, htarget, hsource]
    have hloc : locals.flatMap Value.hidden = [] := by
      simp only [List.flatMap_eq_nil_iff]
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
      rfl
    simp only [List.flatMap_append, List.flatMap_cons, hloc, List.nil_append]
    rfl
  have hanchT : target.anchors = source.anchors := by
    have hfa : ∀ Ω' : Env, Ω'.anchors = (Ω'.bindings.map Prod.snd).flatMap Value.anchorList := by
      intro Ω'
      rw [Env.anchors_eq_flatMap, List.flatMap_map]
    rw [hfa target, hfa source, htarget, hsource]
    have hloc : locals.flatMap Value.anchorList = [] := by
      simp only [List.flatMap_eq_nil_iff]
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
      rfl
    simp only [List.flatMap_append, List.flatMap_cons, hloc, List.nil_append]
    rfl
  have hWT : Env.hctx Γ.freeze target = Env.hctx Γ.freeze source :=
    id (Env.hctx_congr (fun x => by rw [hhidT]) (fun p => by rw [hanchT]))
  have hhidS : Env.HiddenWf Γ source := hinv.hiddenWf
  let Γs := Γ.freeze.extend source.hidden []
  let Γw := Env.hctx Γ.freeze source
  have hlocalWF : ∀ v ∈ locals, v.WellFormed D Δ Γw ∅ := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    simp only [Value.WellFormed]
    exact (htypes p.2 (List.mem_append_left _ (List.mem_map.mpr
      ⟨p, List.mem_append_right _ hp, rfl⟩)))
  have houtWF : out.WellFormed D Δ Γw ∅ := by
    simp only [out, Value.WellFormed]
    exact (htypes f_d.output (List.mem_append_right _ (List.mem_singleton_self _)))
  have hlocalLive : ∀ v ∈ locals, v.AllValidLifetimes Γs := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    simp [Value.AllValidLifetimes]
  have hlocalLoans : ∀ v ∈ locals, v.loans = [] := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    simp [Value.loans]
  have houtLive : out.AllValidLifetimes Γs := by simp [out, Value.AllValidLifetimes]
  have houtLoans : out.loans = [] := by simp [out, Value.loans]
  have hsourceWF : Env.WellFormedAndLive D Δ Γ.freeze source :=
    hinv.core.wellFormedAndLive.freeze hhidS.not_live
  have hsWF : ∀ v ∈ args ++ Ω.bindings.map Prod.snd, v.WellFormed D Δ Γw ∅ := by
    rw [← hsource]
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact hsourceWF.bindingsWf p hp
  have hsLive : ∀ v ∈ args ++ Ω.bindings.map Prod.snd, v.AllValidLifetimes Γs := by
    rw [← hsource]
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact Value.AllValidLifetimes.hctx_iff.mp <| hsourceWF.allLive p hp
  have htWF : ∀ p ∈ target.bindings, p.2.WellFormed D Δ (Env.hctx Γ.freeze target) ∅ := by
    intro p hp
    rw [hWT]
    apply entry_forall hsWF hlocalWF houtWF p.2
    rw [← htarget]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have htLive : Env.AllValidLifetimes Γ.freeze target := by
    intro p hp
    rw [Value.AllValidLifetimes.hctx_iff, hhidT]
    apply entry_forall hsLive hlocalLive houtLive p.2
    rw [← htarget]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨hfwd, hback⟩ := entry_reads hsource htarget hlocalLoans houtLoans
  have hlocalBottom : ∀ w ∈ locals, ∃ τ, w = .bot none τ := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
    exact ⟨p.2.subst σ, rfl⟩
  have horigin : ∀ {π v}, (∀ τ, v ≠ .bot none τ) → EnvRead target π v →
      ∃ π₀, EnvRead source π₀ v :=
    entry_nonbottom_read_origin hsource htarget hlocalBottom ⟨_, rfl⟩
  have hsymbol : ∀ {π s vis lit}, EnvRead target π (.lit (some (s, vis)) lit) →
      ∃ π₀, EnvRead source π₀ (.lit (some (s, vis)) lit) := by
    intro π s vis lit hr
    exact horigin (fun τ he => by cases he) hr
  have hconditional : ∀ {π s b v τ_i_0 τ}, EnvRead target π (.ifThenElse s b v τ_i_0 τ) →
      ∃ π₀ v₀ τ₀_i_0 τ₀, EnvRead source π₀ (.ifThenElse s b v₀ τ₀_i_0 τ₀) := by
    intro π s b v τ_i_0 τ hr
    obtain ⟨π₀, hr₀⟩ := horigin (fun τ he => by cases he) hr
    exact ⟨π₀, v, τ_i_0, τ, hr₀⟩
  have hwf := wellFormed_relocate _ hsourceWF hWT htWF htLive hfwd hback
    hsymbol hconditional
  have hclosed : target.ClosedCycles := closedCycles_relocate _ hinv.closedCycles hfwd hback
  have hacyc' : target.BorrowDepAcyclic := acyclic_relocate _ hinv.borrowDepAcyclic hback
  have hΓ : BC.Ctx.Le Γ Γ.freeze :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  have hdrop : Env.AnonDroppable D Δ (Env.hctx Γ.freeze source) Ω :=
    Env.AnonDroppable.mono (Env.hctx_le_mono hΓ hhidS.not_live hhidS.not_live)
      hinv.core.anonDroppable
      (fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (by
        rw [hhidden source, hsource, List.flatMap_append]
        exact List.mem_append_right _ (by rw [← hhidden Ω]; exact hη))))
  have hsel :
      Env.OuterFrozen Γ.freeze (Env.consAnonList [] target) ∧
      (Env.consAnonList [] target).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ.freeze (Env.consAnonList [] target) ∧
      Env.FrozenKillSteps D Δ Γ.freeze (Env.consAnonList [] target) := by
    /- Call entry turns the caller frame into an outer frame and the held arguments into named
       parameters. The arguments carry no hidden initial lifetime (`hheld`); the views and
       initial lifetimes of the named caller bindings are live in `Γ` (`hidden_wf`,
       `hidden_pinned`, `Value.initLfts_live`), hence frozen in `Γ.freeze`; an outer borrow
       whose initial lifetime is not frozen in `Γ.freeze` has a hidden one (it is live in
       `Γ ∪ {hidden(Ω), ∅}`), so it was subject to `frozen_kill_steps` already. -/
    have hD : D.WellFormed := hsourceWF.declsWf
    have hle : BC.Ctx.Le (Env.hctx Γ source) (Env.hctx Γ.freeze source) :=
      Env.hctx_le_mono hΓ hhidS.not_live hhidS.not_live
    have htb : target.bindings = (FunDecl.envCall f_d σ values).bindings ++ Ω.bindings := by
      simp [target, Env.pushCallFrame, Env.bindings, List.filterMap_append]
    have hsb : source.bindings = args.map (fun v => (BC.Binder.anon, v)) ++ Ω.bindings :=
      Env.bindings_consAnonList _ _
    have hlenC : (FunDecl.envCall f_d σ values).bindings.length =
        locals.length + args.length + 1 := by
      have h := congrArg List.length htarget
      simp only [List.length_map, htb, List.length_append, List.length_cons] at h
      omega
    have hnamedMap : ∀ i x v, source.bindings[i]? = some (BC.Binder.named x, v) →
        target.bindings[entryRoot locals.length args.length i]? =
          some (BC.Binder.named x, v) := by
      intro i x v h
      rw [hsb] at h
      by_cases hi : i < args.length
      · rw [List.getElem?_append_left (by simpa using hi)] at h
        simp [hi] at h
      · rw [List.getElem?_append_right (by simp; omega)] at h
        simp only [List.length_map] at h
        rw [htb, entryRoot, if_neg hi, List.getElem?_append_right (by omega), hlenC]
        have he : locals.length + i + 1 - (locals.length + args.length + 1) =
            i - args.length := by omega
        rw [he]
        exact h
    have hvisMap : ∀ π₀ : Path, source.VisiblePath π₀ →
        target.VisiblePath (rootPath (entryRoot locals.length args.length) π₀) := by
      rintro π₀ ⟨x, v, hget, hv⟩
      exact ⟨x, v, hnamedMap _ _ _ hget, hv⟩
    have hreadBack : ∀ (i : Nat) (P : PathElems) (v : Value),
        EnvRead target ⟨entryRoot locals.length args.length i, P⟩ v →
          EnvRead source ⟨i, P⟩ v := by
      intro i P v h
      cases h with
      | base hl hr => exact .base ((entry_lookup hsource htarget i).symm.trans hl) hr
    have hbinderBack : ∀ i x v,
        target.bindings[entryRoot locals.length args.length i]? = some (BC.Binder.named x, v) →
          source.bindings[i]? = some (BC.Binder.named x, v) ∨
            (i < args.length ∧ source.bindings[i]? = some (BC.Binder.anon, v)) := by
      intro i x v h
      have hl : source.lookup i = some v := by
        rw [← entry_lookup hsource htarget i]
        simp [Env.lookup, h]
      by_cases hi : i < args.length
      · have hs : source.bindings[i]? = some (BC.Binder.anon, args[i]) :=
          Env.consAnonList_bindings_getElem?_lt hi
        have hv : args[i] = v := by simpa [Env.lookup, hs] using hl
        exact Or.inr ⟨hi, by rw [hs, hv]⟩
      · left
        rw [hsb, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map]
        rw [htb, entryRoot, if_neg hi, List.getElem?_append_right (by omega), hlenC] at h
        have he : locals.length + i + 1 - (locals.length + args.length + 1) =
            i - args.length := by omega
        rw [he] at h
        exact h
    have hINFNHback : ∀ (π₀ : Path) (α₀ : Lifetime),
        target.InsideFoldedNotHiding (rootPath (entryRoot locals.length args.length) π₀) α₀ →
          source.InsideFoldedNotHiding π₀ α₀ ∨
            source.InsideFoldedNotHidingHeld args.length π₀ α₀ := by
      rintro π₀ α₀ ⟨⟨p, P⟩, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, ⟨x, v, hv, hvP⟩,
        hr, hη, hυ, hvυ⟩
      simp only [rootPath] at hpos hprojs
      subst hpos
      rcases hbinderBack _ _ _ hv with hs | ⟨hi, hs⟩
      · exact Or.inl ⟨⟨π₀.pos, P⟩, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hprojs,
          ⟨x, v, hs, hvP⟩, hreadBack _ _ _ hr, hη, hυ, hvυ⟩
      · exact Or.inr ⟨⟨π₀.pos, P⟩, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, v, rfl, hprojs, hi, hs,
          hvP, hreadBack _ _ _ hr, hη, hυ, hvυ⟩
    have hliveΓ : ∀ a, BC.LftLive Γs a → a ∉ source.hidden → a ∈ Γ.live := by
      intro a hl hn
      rcases (BC.LftCtx.extend_nil_live _ _ a).mp hl with h | h
      · exact h
      · exact absurd h hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Env.OuterFrozen Γ.freeze target
      intro x v hm
      have hm' : (BC.Binder.named x, v) ∈ Ω.bindings := by
        simpa [target, Env.outFrames_pushCallFrame _ _ (FunDecl.envCall_noFrame f_d σ values)]
          using hm
      have hmS : (BC.Binder.named x, v) ∈ source.bindings := by
        rw [hsb]
        exact List.mem_append_right _ hm'
      have hval := Value.AllValidLifetimes.hctx_iff.mp (hsourceWF.allLive _ hmS)
      intro a ha
      by_cases hh : a ∈ source.hidden
      · /- a hidden initial lifetime is protected in the caller (`hidden_pinned`), hence frozen
           hidden in the callee: `frz(freezeall(Γ), Ω) ⊇ prot(Γ, Ω)` -/
        refine Finset.mem_union_right _ ?_
        rcases Finset.mem_union.mp ha with ha | ha
        · have hm₀ : a ∈ source.hidden.toFinset ∩ v.toBC.lifetimes :=
            Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, ha⟩
          rw [hhidS.2.2.1 x v hmS] at hm₀
          simp at hm₀
        · have hp := Env.prot_subset_prot Γ source (hinv.hiddenPinned x v hmS
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, ha⟩))
          exact Env.reach_mono_of_anchors (fun _ h => Finset.mem_union_left _ h)
            (fun p hp => by rw [hanchT]; exact hp) hp
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (hliveΓ a ?_ hh))
        rcases Finset.mem_union.mp ha with ha | ha
        · exact BC.Value.lifetimes_allLive
            (toBC_allLive ((hsourceWF.bindingsWf _ hmS).weak hD) hval rfl) a ha
        · exact Value.initLfts_live v hval a ha
    · change target.HiddenPinned Γ
      intro x v hm
      rw [hhidT, Env.prot_congr rfl hhidT hanchT]
      rw [htb] at hm
      rcases List.mem_append.mp hm with hc | hΩ
      · have hv : v ∈ (FunDecl.envCall f_d σ values).bindings.map Prod.snd :=
          List.mem_map.mpr ⟨_, hc, rfl⟩
        simp [FunDecl.envCall, Env.bindings, List.filterMap_map] at hv
        intro a ha
        obtain ⟨hh, hi⟩ := Finset.mem_inter.mp ha
        rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, _, k, hk, rfl⟩ | rfl
        · simp [Value.initLfts] at hi
        · have hlt : k < f_d.inputs.length := by
            have := List.mem_zipIdx hk
            omega
          exact hheld (values k) (List.mem_reverse.mpr
            (List.mem_map.mpr ⟨k, List.mem_range.mpr hlt, rfl⟩)) a hi
            (List.mem_toFinset.mp hh)
        · simp [Value.initLfts] at hi
      · exact hinv.hiddenPinned x v (by rw [hsb]; exact List.mem_append_right _ hΩ)
    · change Env.PinnedLinks D Δ Γ.freeze target
      intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
      obtain ⟨π₀, hr₀, rfl⟩ := hback (by simp [Value.loans]) hr
      obtain ⟨π_l, vis, α_l, τ_f, τs, hl, hsub, htyp⟩ :=
        hinv.pinnedLinks π₀ ℓ α₀ _ τ_p_0 τ_p τ_c v_c hr₀
      simp only [hWT]
      exact ⟨rootPath (entryRoot locals.length args.length) π_l, vis, α_l, τ_f, τs, hfwd hl,
        BC.Subtype.mono hle hsub, HasType.mono hle htyp⟩
    · change Env.FrozenKillSteps D Δ Γ.freeze target
      have hP : Env.prot Γ.freeze target = Env.prot Γ source :=
        Env.prot_congr rfl hhidT hanchT
      have hIFHCfwd : ∀ (π₀ : Path) (α₀ : Lifetime), source.InsideFoldedHidingChain π₀ α₀ →
          target.InsideFoldedHidingChain (rootPath (entryRoot locals.length args.length) π₀)
            α₀ := by
        rintro π₀ α₀ ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hmem⟩
        refine ⟨rootPath (entryRoot locals.length args.length) π_f, e, S, T, n, αs, τs, υs, ηs,
          ζ, φ, by simp [rootPath, hpos], hprojs, hfwd hr, ?_⟩
        rwa [Env.chain_congr hhidT hanchT]
      rintro π ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
      obtain ⟨π₀, hr₀, rfl⟩ := hback (by simp [Value.loans]) hr
      have hα : α₀ ∈ source.hidden.toFinset \ Env.prot Γ source := by
        rcases hcond with h | ⟨-, hfr⟩
        · rw [hhidT] at h
          simpa only [hP] using h
        · exfalso
          have hlive : BC.LftLive Γs α₀ := (hsourceWF.allLive_read hr₀).1
          by_cases hn : α₀ ∈ source.hidden
          · exact hfr (Finset.mem_union_right _ (by rw [hhidT]; exact List.mem_toFinset.mpr hn))
          · exact hfr (Finset.mem_union_left _ (Finset.mem_union_left _ (hliveΓ α₀ hlive hn)))
      have hfold' := hfold.imp_right fun hn' hi => hn' (hIFHCfwd _ _ hi)
      obtain ⟨hn, hk⟩ := hinv.frozenKillSteps.1 π₀ ℓ α₀ α τ_p_0 τ_p w
        ⟨hr₀, fun hv => hnv (hvisMap _ hv), Or.inl hα, hfold'⟩
      simp only [hWT]
      refine ⟨fun h => ?_, fun h => HasType.mono (hle.kill (some α₀)) (hk h)⟩
      rcases h with h | h
      · exact HasType.mono hle (hn (Or.inl h))
      · rcases hINFNHback _ _ h with h | h
        · exact HasType.mono hle (hn (Or.inr h))
        · exact HasType.mono hle
            (hinv.frozenKillSteps.2 π₀ ℓ α₀ α τ_p_0 τ_p w hr₀ (Or.inl hα) hfold' h)
  -- the callee frame adds bottoms only; the context is frozen, with the same dead lifetimes
  have hacT : Env.AnchorsContained Γ.freeze (Env.consAnonList [] target) := by
    have hle : BC.Ctx.Le (Env.hctx Γ source) (Env.hctx Γ.freeze source) :=
      Env.hctx_le (BC.Ctx.Le.extend_nil_mono hΓ hhidS.not_live hhidS.not_live)
        fun _ _ h _ => .inl h
    have hanchT : target.anchors = source.anchors := by
      have hfa : ∀ Ω' : Env, Ω'.anchors = (Ω'.bindings.map Prod.snd).flatMap Value.anchorList := by
        intro Ω'
        rw [Env.anchors_eq_flatMap, List.flatMap_map]
      rw [hfa target, hfa source, htarget, hsource]
      have hloc : locals.flatMap Value.anchorList = [] := by
        simp only [List.flatMap_eq_nil_iff]
        intro v hv
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
        rfl
      simp only [List.flatMap_append, List.flatMap_cons, hloc, List.nil_append]
      rfl
    have hKT : Env.hctx Γ.freeze target = Env.hctx Γ.freeze source :=
      Env.hctx_congr (fun x => by rw [hhidT]) (fun p => by rw [hanchT])
    have hac : Env.AnchorsContained Γ source := hinv.anchorsContained
    have hsrc : ∀ w ∈ args ++ Ω.bindings.map Prod.snd,
        w.AnchorsContained (Env.hctx Γ.freeze source) := by
      rw [← hsource]
      intro w hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      exact (hac p.1 p.2 hp).ctxLe hle
    rw [Env.consAnonList_nil]
    intro b v hm
    rw [hKT]
    refine entry_forall (locals := locals) (out := out) hsrc (fun w hw => ?_) trivial v ?_
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
      trivial
    · rw [← htarget]
      exact List.mem_map.mpr ⟨(b, v), hm, rfl⟩
  have hvfT : Env.VarPayloadsFrozen Γ.freeze (Env.consAnonList [] target) := by
    have hvS : Env.VarPayloadsFrozen Γ source := hinv.varFrozen
    rw [Env.consAnonList_nil]
    refine Env.VarPayloadsFrozen.of_payloads fun p hp => ?_
    have hm : p.2 ∈ locals ++ (args ++ out :: Ω.bindings.map Prod.snd) := by
      rw [← htarget]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    refine entry_forall (P := fun v => ∀ w ∈ Call.varPayloads v, w.Frozen Γ.freeze)
      (fun v hv w hw => ?_) (fun v hv w hw => ?_) (fun w hw => ?_) p.2 hm
    · rw [← hsource] at hv
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
      exact Value.Frozen.mono (fun a ha => Finset.mem_union_right _ ha) (hvS.payload hq hw)
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
      simp [Call.varPayloads] at hw
    · simp [out, Call.varPayloads] at hw
  refine Env.SimInvariant.PreFlip.toSimV (hvf := hvfT) ?_
  refine ⟨⟨?_, ?_, hsel.1⟩, ?_, hacyc', ?_,
    hsel.2.1.mono_live (fun _ h => h), hsel.2.2.1,
    Env.frozenKillStepsHeld_zero.mpr hsel.2.2.2,
    by simpa only [Env.consAnonList_nil] using
      Env.OuterRevealedCovered.of_live_frozen htLive
        (fun a ha => Finset.mem_union_left _ ha), hacT⟩
  · rw [Env.consAnonList_nil]
    exact hwf
  · show Env.AnonDroppable D Δ (Env.hctx Γ.freeze (Env.consAnonList [] target)) _
    rw [Env.consAnonList_nil, hWT]
    intro b v hm hb
    subst b
    have hno : (.anon, v) ∉ (FunDecl.envCall f_d σ values).bindings := by
      simp [FunDecl.envCall, Env.bindings, List.filterMap_map]
    have hm' : (.anon, v) ∈ (FunDecl.envCall f_d σ values).bindings ∨
        (.anon, v) ∈ Ω.bindings := by
      simpa [target, Env.pushCallFrame, Env.bindings] using hm
    exact hdrop (hm'.resolve_left hno) rfl
  · rw [Env.consAnonList_nil]
    exact hclosed
  · rw [Env.consAnonList_nil]
    obtain ⟨hnd, hdisj, _, hanchors⟩ := hhidS
    have hlft : Γ.freeze.lifetimes = Γ.lifetimes := by
      simp only [BC.LftCtx.lifetimes, BC.LftCtx.freeze, ← Finset.union_assoc, Finset.union_idempotent]
    refine ⟨hhidT ▸ hnd, by rw [hhidT, hlft]; exact hdisj, ?_, ?_⟩
    · /- The arguments, anonymous in the caller, become named parameters of the callee:
         their BC views are BC's argument values, valid in `Γ`, hence avoid `hidden(Ω)`. -/
      rename_i hnamed
      intro x v hm
      rw [hhidT]
      have hm' : (.named x, v) ∈ (FunDecl.envCall f_d σ values).bindings ∨
          (.named x, v) ∈ Ω.bindings := by
        simpa [target, Env.pushCallFrame, Env.bindings] using hm
      rcases hm' with hc | hΩ
      · have hv : v ∈ (FunDecl.envCall f_d σ values).bindings.map Prod.snd :=
          List.mem_map.mpr ⟨_, hc, rfl⟩
        simp [FunDecl.envCall, Env.bindings, List.filterMap_map] at hv
        rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, _, k, hk, rfl⟩ | rfl
        · simp [Value.toBC, BC.Value.lifetimes]
        · have hlt : k < f_d.inputs.length := by
            have := List.mem_zipIdx hk
            omega
          refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
          obtain ⟨hh, hl⟩ := Finset.mem_inter.mp ha
          have hlive := BC.Value.lifetimes_allLive (hargsBC k hlt) a hl
          have hmem : a ∈ source.hidden.toFinset ∩ Γ.lifetimes :=
            Finset.mem_inter.mpr ⟨hh, by
              simp only [BC.LftCtx.lifetimes, Finset.mem_union]
              exact Or.inl (Or.inl hlive)⟩
          rw [hdisj] at hmem
          exact Finset.notMem_empty a hmem
        · simp [Value.toBC, BC.Value.lifetimes]
      · exact hnamed x v (by
          rw [Env.bindings_consAnonList]
          exact List.mem_append_right _ hΩ)
    · intro b v hm
      have hmem : v ∈ target.bindings.map Prod.snd := List.mem_map.mpr ⟨(b, v), hm, rfl⟩
      rw [htarget] at hmem
      rcases List.mem_append.mp hmem with hl | hrest
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
        trivial
      · have hsrc : v ∈ source.bindings.map Prod.snd ∨ v = out := by
          rw [hsource]
          rcases List.mem_append.mp hrest with ha | hr
          · exact Or.inl (List.mem_append_left _ ha)
          · rcases List.mem_cons.mp hr with he | hr
            · exact Or.inr he
            · exact Or.inl (List.mem_append_right _ hr)
        rcases hsrc with hsrc | rfl
        · obtain ⟨⟨b₀, v₀⟩, hm₀, rfl⟩ := List.mem_map.mp hsrc
          exact hanchors b₀ _ hm₀
        · trivial

end BorrowCheck.LLBCA.Call

end
