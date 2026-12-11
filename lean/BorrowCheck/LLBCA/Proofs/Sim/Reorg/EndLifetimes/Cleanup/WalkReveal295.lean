module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkStepQ183
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ResUntracked
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormKit

/-!
# The covers across a direct walk write, from RES-L and an unburied leaf path (round m295B)

The row `Env.WalkOpen.walkCarry_m139A` owes the `reveal` component (`Call.Env.RevealCarry`) of the
caller kill carry across a walk write step, for a family `(L, Φ)` whose tracked lifetimes are
frozen at the walk (the tie to the walk's gate). Its open point (rounds m191A, m241I, m245I) is a
node crossed by the written path whose hard initial lifetime is tracked: on a loan spine it is a
live reservation `RL(true)` (`Value.LoanSpineAlong.hardInitLfts_m83I`).

This file proved the carry inside the envelope `Env.WalkRevealGood_m295B` (deleted in round m298B);
its kit is used by `Cleanup/WalkReveal298.lean`:

* `Value.LandedAt.noHide_m295B`: a landing of a lifetime that is not hidden is not through a fold
  hiding its anchor chain (the chain of a non-hidden lifetime is empty);
* `Call.Env.ResLanded_m245I.untracked_m295B`: with RES-L (m245I), a live reservation read on an
  unburied folded spine has no tracked hard initial lifetime — it would be landed, hence off
  every folded spine, deep below `⊥` or in activated content, and each of these passes to the
  leaf path, which is none of them;
* `Call.Value.insertSrc_trackedNodes_m295B`, `Call.Env.RevealCarry.insertSrc_lsp_m295B`: the
  generalization of m191A's insertion kit (`Call.Value.insertAt_trackedNodes_m191A`) to any node
  written along a loan spine whose children are behind forgettability sources and whose hard
  initial lifetimes are untracked (`⊥(some c)`, `RL(false)`, `VML`);
* (round m298B) the envelope `Env.WalkRevealGood_m295B` and its theorem `Env.revealCarry_good_m295B`
  are superseded by `Env.PostWalkStepW.revealCarry_m298B` / `Env.PostWalkStepAL_m140D.revealCarry_m298B`
  (`Cleanup/WalkReveal298.lean`: every leaf, chains included, from RES-L and the step clause
  `Env.WalkPathUnburied_m298B`), and deleted.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### A tracked live reservation is not on an unburied folded spine -/

/-- **A landing of a lifetime that is not hidden is not through a hiding fold** (round m295B): a
    fold hiding `a` or a lifetime of its anchor chain has `a` hidden
    (`Call.Env.InsideFoldedHidingChain.mem_hidden`). -/
theorem Value.LandedAt.noHide_m295B {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    {P : PathElems} {a : Lifetime} (hb : Ω.bindings[i]? = some (b, root)) (ha : a ∉ Ω.hidden)
    (h : root.LandedAt D Ω P a) :
    ¬ root.FoldedSpineAlong P ∨ root.BelowBotD D P ∨ root.InArlArbContent P := by
  unfold Value.LandedAt at h
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact absurd (Call.Env.InsideFoldedHidingChain.mem_hidden (h.toEnv hb)) ha

/-- **RES-L leaves no tracked live reservation on an unburied folded spine** (round m295B): a live
    reservation of a named binding of the outer frames at depth `d`, read at a folded spine `R`
    whose extension `R ++ S` is neither deep below `⊥` nor in activated content, has no hard
    initial lifetime tracked at depth `d`, when the tracked lifetimes are not hidden. -/
theorem Call.Env.ResLanded_m245I.untracked_m295B {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {p : Nat} {x : String} {root : Value} {R S : PathElems}
    (hres : Call.Env.ResLanded_m245I D L Φ Ω) (hnh : ∀ d a, a ∈ L d → a ∉ Φ d → a ∉ Ω.hidden)
    (hget : Ω.bindings[p]? = some (.named x, root)) (hsp : root.FoldedSpineAlong R)
    (hunb : ¬ root.BelowBotD D (R ++ S) ∧ ¬ root.InArlArbContent (R ++ S))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {c : Value} {vis : Bool}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty} {ts : List BC.Ty}
    (hy : Read root R (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f ts)) {d : Nat}
    (hd : Call.Env.outOffset (d + 1) Ω ≤ p) {a : Lifetime} (ha : a = α₀ ∨ a = β₀) :
    a ∉ L d \ Φ d := by
  intro hmem
  obtain ⟨haL, haΦ⟩ := Finset.mem_sdiff.mp hmem
  rcases Value.LandedAt.noHide_m295B hget (hnh d a haL haΦ)
      (hres d p x root R ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hget hy a ha haL haΦ) with h | h | h
  · exact h hsp
  · obtain ⟨Q, v, τ, S₁, S₂, A, hR, hanc, hst⟩ := h
    exact hunb.1 ⟨Q, v, τ, S₁, S₂ ++ S, A, by rw [hR]; simp only [List.append_assoc], hanc, hst⟩
  · obtain ⟨Q₀, R', u, hR, hr, hu⟩ := h
    exact hunb.2 ⟨Q₀, R' ++ S, u, by rw [hR]; simp only [List.append_assoc, List.cons_append],
      hr, hu⟩

/-- A loan spine through `P' ++ S` is one through `P'`. -/
theorem Value.LoanSpineAlong.of_append_m295B {act : Bool} :
    ∀ {P' S : PathElems} {v : Value}, v.LoanSpineAlong act (P' ++ S) → v.LoanSpineAlong act P'
  | [], _, _, _ => trivial
  | e :: P', S, v, h => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.LoanSpineAlong.of_append_m295B hP⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact h.elim
      | box w =>
          cases e with
          | deref => exact Value.LoanSpineAlong.of_append_m295B (v := w) h
          | var | field | loan | cycle | bot | ifThenElse => exact h.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref => exact Value.LoanSpineAlong.of_append_m295B (v := w) h
          | var | field | loan | cycle | bot | ifThenElse => exact h.elim
      | adt T n cons hd τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hP⟩ := h
                  exact ⟨w, hw, Value.LoanSpineAlong.of_append_m295B hP⟩
              | var | deref | loan | cycle | bot | ifThenElse => exact h.elim
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.LoanSpineAlong.of_append_m295B hP⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact h.elim
      | fakeMutLoan α w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.of_append_m295B (v := w) h
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | shrLoan vis ℓ α w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.of_append_m295B (v := w) h
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f ts =>
          cases res with
          | true =>
              cases e with
              | loan => exact Value.LoanSpineAlong.of_append_m295B (v := w) h
              | var | deref | field | cycle | bot | ifThenElse => exact h.elim
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim
      | ifThenElse s b w τ₀ τ =>
          cases e with
          | ifThenElse => exact Value.LoanSpineAlong.of_append_m295B (v := w) h
          | var | deref | field | loan | cycle | bot => exact h.elim
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan => exact ⟨h.1, Value.LoanSpineAlong.of_append_m295B (v := w) h.2⟩
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan => exact ⟨h.1, Value.LoanSpineAlong.of_append_m295B (v := w) h.2⟩
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
      | bot | fnPtr => simp [Value.LoanSpineAlong] at h

namespace Call

variable {Δ : TyVarCtx}

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}

/-! ### The insertion of a forgettability-source node along a loan spine -/

/-- **The covers of the tracked nodes across the write, along a loan spine, of a node whose
    children are behind forgettability sources and whose hard initial lifetimes are untracked**
    (round m295B; m191A's `Value.insertAt_trackedNodes_m191A` for any such node `nd`: the
    `⊥(some c)` of a `⊥` leaf, the `RL(false)` of a de-reservation, the `VML` of a VML leaf): a
    tracked node of the new field is a node of the old one at the same path, off the written path
    (a crossed node has no tracked hard initial lifetime, `hcrossF`), and each of its covers has a
    counterpart (`Value.forgettable_branch_lsp`). -/
theorem Value.insertSrc_trackedNodes_m295B {G : BC.LftCtx} {F : Finset Lifetime}
    {f nd f' : Value} {P : PathElems} (hD : D.WellFormed) (hwfv : f.WeakWellFormed D Δ)
    (hP : f.LoanSpineAlong false P) (hwP : Write f P nd f')
    (hhard : ∀ a ∈ nd.hardInitLfts, a ∉ F)
    (hsrc : ∀ e T u, Read nd (e :: T) u → ¬ nd.ForgetFreeAlong (e :: T))
    (hcrossF : ∀ P' S y, P = P' ++ S → S ≠ [] → Read f P' y → f.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ F) :
    ∀ {T' : PathElems} {u : Value}, Read f' T' u → f'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read f T' u ∧ f.ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read f R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁ <+: R₁' ∧ R₁' <+: T' ∧ Read f' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC := by
  intro T' u hu hff hob _
  rcases Write.read_cases hwP hu with ⟨⟨hPT, hTP⟩, hx⟩ | ⟨S, rfl, hnS⟩ |
    ⟨S, hPS, hSne, x, hx, hwx⟩
  · have hffs : f.ForgetFreeAlong T' :=
      Write.forgetFreeAlong_back_above hwP (fun e S h' => hPT ⟨e :: S, h'.symm⟩) hff
    refine ⟨hx, hffs, ?_⟩
    intro R₁ w Α inside hR hw₁ hf
    by_cases hRP : R₁ <+: P
    · obtain ⟨Pr, rfl⟩ := hRP
      obtain ⟨Tr, rfl⟩ := hR
      obtain ⟨w₀, w₀', hw₀, hwT, hwR⟩ := Write.split hwP
      obtain rfl := Read.det hw₀ hw₁
      obtain ⟨m, hm, hmT⟩ := Read.split hx
      obtain rfl := Read.det hm hw₁
      obtain ⟨R, w', -, hRT, -, hr', hcov⟩ := Value.forgettable_branch_lsp hD Pr
        (Value.LoanSpineAlong.read_suffix R₁ hP hw₁) (hwfv.read hw₁) hwT hmT
        (fun h' => hPT ((List.prefix_append_right_inj R₁).mpr h'))
        (fun h' => hTP ((List.prefix_append_right_inj R₁).mpr h')) hf
      exact ⟨R₁ ++ R, w', List.prefix_append _ _, (List.prefix_append_right_inj R₁).mpr hRT,
        hwR.readback.append hr', hcov⟩
    · have hPR : ¬ P <+: R₁ := fun h' => hPT (h'.trans hR)
      exact ⟨R₁, w, List.prefix_refl _, hR, (Write.read_disjoint_value hwP ⟨hPR, hRP⟩).mpr hw₁,
        Α, inside, hf⟩
  · exfalso
    obtain ⟨a, ha, haF⟩ := hob
    cases S with
    | nil =>
        obtain rfl := Read.det hnS (.base rfl rfl)
        exact hhard a ha haF
    | cons e S' =>
        exact hsrc e S' u hnS (Value.forgetFreeAlong_append_read hff hwP.readback)
  · exfalso
    obtain ⟨a, ha, haF⟩ := hob
    obtain ⟨e, S', rfl⟩ : ∃ e S', S = e :: S' := by
      cases S with
      | nil => exact absurd rfl hSne
      | cons e S' => exact ⟨e, S', rfl⟩
    have hffs : f.ForgetFreeAlong T' :=
      Write.forgetFreeAlong_back_above hwP (fun e₁ S₁ h' => by
        have hl := congrArg List.length h'
        rw [hPS] at hl
        simp only [List.length_append, List.length_cons] at hl
        omega) hff
    rw [Write.hardInitLfts_cons hwx] at ha
    exact hcrossF T' (e :: S') x hPS (List.cons_ne_nil _ _) hx hffs a ha haF

/-- **`Env.RevealCarry` across the write of a forgettability-source node along a loan spine of a
    folded value's field** (round m295B; m191A's `Env.RevealCarry.insertAt_lsp_m191A` for the
    nodes of `Value.insertSrc_trackedNodes_m295B`): the node's hard initial lifetimes (`hhard`)
    and the crossed nodes' (`hcrossF`) are asked untracked at the depths whose OUTER frames hold
    the binding only (`outOffset (d + 1) Ω ≤ p`, m244B's correction). -/
theorem Env.RevealCarry.insertSrc_lsp_m295B {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {nd f' : Value} (hD : D.WellFormed)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].LoanSpineAlong false P)
    (hwP : Write vs[k] P nd f')
    (hsrc : ∀ e T u, Read nd (e :: T) u → ¬ nd.ForgetFreeAlong (e :: T))
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hhard : ∀ (d : Nat), Env.outOffset (d + 1) Ω ≤ p → ∀ a ∈ nd.hardInitLfts, a ∉ L d)
    (hcrossF : ∀ (d : Nat), Env.outOffset (d + 1) Ω ≤ p → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ L d) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw (by rw [hW]; exact BC.Ctx.Le.refl _)
    fun d F π' hF hp' _ hr' hw' hp => by
      by_cases hlt : π'.pos < (Env.outFrames^[d] Ω).curFrame.bindings.length
      · obtain ⟨_, _, hΩ⟩ := hw'
        refine hp.of_outFrames_eq ?_
        rw [hΩ]
        exact Env.outFrames_update_of_lt _ _ _ hlt
      · have hge : Env.outOffset (d + 1) Ω ≤ p := by
          rw [Env.outOffset_succ_iterate]
          have := hp'
          simp only at this
          omega
        exact Env.RevealPayload.envWrite hr' hw' fun _ _ hl hrd hwr =>
          hp.fieldRewrite hk hl hrd hwr
            (Value.insertSrc_trackedNodes_m295B hD hwfv hP hwP
              (fun a ha haF => hhard d hge a ha (hF haF)) hsrc
              fun P' S y hS hSn hy hff a ha haF =>
                hcrossF d hge P' S y hS hSn hy hff a ha (hF haF))

/-! ### The insertion of a wrapper over the kept node along a loan spine (moved paths) -/

/-- **`Env.RevealPayload.fieldRewrite` with moved paths** (round m295B): a tracked node of the new
    field at `T'` is a node of the source field at some path `U` (not necessarily `T'`: the
    wrapped node of an ARL wrap moves one `.loan` down), forget-free there, and each of its
    covers has a counterpart in the new field at a prefix of `T'`. -/
theorem Env.RevealPayload.fieldRewriteMoved_m295B {G : BC.LftCtx} {F : Finset Lifetime} {E : Env}
    {i : Nat} {root root' f' : Value} {Q : PathElems} (hk : k < vs.length)
    (hp : Env.RevealPayload D Δ G F E) (hl : E.lookup i = some root)
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hw : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) root')
    (hfield : ∀ {T' : PathElems} {u : Value}, Read f' T' u → f'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ U, Read vs[k] U u ∧ vs[k].ForgetFreeAlong U ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: U →
          Read vs[k] R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁' <+: T' ∧ Read f' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC) :
    Env.RevealPayload D Δ G F (E.update i root') := by
  have hQ' := hw.readback
  have hct : (Value.adt T n false h τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular
      (Value.adt T n false h τs (vs.set k f') ηs ζ φ).toBC
      (Value.adt T n false h τs vs ηs ζ φ).toBC := fun _ => by
    rw [Value.toBC_fold_content h vs]
    exact BC.Subtype.refl' _
  have hpre := Write.forgettable_pre_or hrK hsub (.inr (by rw [Value.toBC_fold_content h vs]))
  have hnode : ∀ {T₀ : PathElems} {u : Value}, Read root' (Q ++ T₀) u →
      root'.ForgetFreeAlong (Q ++ T₀) → (∃ a ∈ u.hardInitLfts, a ∈ F) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ j T' U v v', T₀ = .field j :: T' ∧ vs[j]? = some v ∧ (vs.set k f')[j]? = some v' ∧
        Read v U u ∧ v.ForgetFreeAlong U ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: U →
          Read v R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁' <+: T' ∧ Read v' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC := by
    intro T₀ u hu hff hob hmb
    obtain ⟨m, hm, hmT⟩ := Read.split hu
    obtain rfl := Read.det hm hQ'
    have hK' := Value.forgetFreeAlong_append_read hff hQ'
    cases T₀ with
    | nil =>
        obtain rfl := Read.det hmT (.base rfl rfl)
        obtain ⟨a, ha, -⟩ := hob
        simp [Value.hardInitLfts] at ha
    | cons e T' =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmT
        have hcf : c.ForgetFreeAlong T' := hK'.2 c hc
        cases e with
        | field j =>
            simp only [Value.childAt] at hc
            by_cases hjk : j = k
            · subst hjk
              rw [List.getElem?_set_self hk, Option.some.injEq] at hc
              subst hc
              obtain ⟨U, hrd, hff', hcov⟩ := hfield hcT hcf hob hmb
              exact ⟨j, T', U, vs[j], f', rfl, List.getElem?_eq_getElem hk,
                List.getElem?_set_self hk, hrd, hff', hcov⟩
            · rw [List.getElem?_set_ne (Ne.symm hjk)] at hc
              exact ⟨j, T', T', c, c, rfl, hc, by rw [List.getElem?_set_ne (Ne.symm hjk)]; exact hc,
                hcT, hcf, fun R₁ w Α inside hR hw₁ hf => ⟨R₁, w, hR, hw₁, Α, inside, hf⟩⟩
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  have hffback : ∀ {j : Nat} {T' U : PathElems} {v : Value}, vs[j]? = some v →
      v.ForgetFreeAlong U → root'.ForgetFreeAlong (Q ++ .field j :: T') →
      root.ForgetFreeAlong (Q ++ .field j :: U) := by
    intro j T' U v hv hvf hff
    refine Value.ForgetFreeAlong.append (Write.forgetFreeAlong_back_above hw (fun e S h' => by
      have := congrArg List.length h'
      simp at this) hff.of_append) fun u hu => ?_
    obtain rfl := Read.det hu hrK
    refine ⟨by simp [Value.forgetSourceAt], fun c hc => ?_⟩
    simp only [Value.childAt, hv, Option.some.injEq] at hc
    subst hc
    exact hvf
  refine hp.write hl (.inr (by rw [Value.toBC_fold_content h vs])) hrK hw hsub ?_
  intro x Q₀ e R y' c' u' _ hmem₀ hvis hy' hct' hyc hu hfree hmb hob hPZ
  left
  obtain ⟨T₀, hZ⟩ := hPZ
  have hZu : Read root' (Q ++ T₀) u' := by
    rw [hZ]
    exact hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  obtain ⟨j, T', U, v, v', rfl, hvj, hvj', hvu, hvf, hcov⟩ :=
    hnode hZu (by rw [hZ]; exact hfree) hob hmb
  have hffQ := hffback hvj hvf (by rw [hZ]; exact hfree)
  have hKc : (Value.adt T n false h τs vs ηs ζ φ).childAt (.field j) = some v := by
    simp [Value.childAt, hvj]
  have hK'c : (Value.adt T n false h τs (vs.set k f') ηs ζ φ).childAt (.field j) = some v' := by
    simp [Value.childAt, hvj']
  /- the container is `K'` itself -/
  have hatK : Q₀ = Q → ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC := by
    intro hQ₀
    subst hQ₀
    obtain rfl := Read.det hy' hQ'
    simp only [List.append_cancel_left_eq, List.cons.injEq] at hZ
    obtain ⟨rfl, rfl⟩ := hZ
    rw [hK'c] at hyc
    cases hyc
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := hp x root _ (.field j) U _ _ u' hmem₀
      ((Write.visibleAlong_iff hw Q₀ fun e S h' => by
        have := congrArg List.length h'
        simp at this).mp hvis) hrK hct hKc hvu hffQ hmb hob
    obtain ⟨R₁', w', ⟨R₂', hR₂'⟩, hw', hf'⟩ := hcov R₁ w Α inside ⟨R₂, hR.symm⟩ hw₁ hf
    exact ⟨R₁', R₂', w', hR₂'.symm, hw', hf'⟩
  rcases List.append_eq_append_iff.mp hZ with ⟨a', hQ₀, hS⟩ | ⟨c₀, hQ, hS⟩
  · cases a' with
    | nil => exact hatK (by simpa using hQ₀)
    | cons e₁ a'' =>
        exfalso
        subst hQ₀
        have h' := ((Read.visibleAlong_append hQ' _).mp hvis).2
        simp [Value.VisibleAlong] at h'
  · cases c₀ with
    | nil => exact hatK (by simpa using hQ.symm)
    | cons e₁ W =>
        simp only [List.cons_append, List.cons.injEq] at hS
        obtain ⟨rfl, rfl⟩ := hS
        subst hQ
        obtain ⟨y, y₁', hy, hwy, hwQ₀⟩ := Write.split hw
        obtain rfl := Read.det hy' hwQ₀.readback
        obtain ⟨c, c₁, hc, hwc, hwe⟩ := Write.split (π₀ := [e]) hwy
        obtain ⟨c₂, hc₂, hc₂r⟩ := Read.cons_iff.mp hwe.readback
        obtain rfl := Read.det hc₂r (.base rfl rfl)
        obtain rfl := Option.some.inj (hc₂.symm.trans hyc)
        obtain ⟨c₃, hyc₀, hc₃⟩ := Read.cons_iff.mp hc
        obtain rfl := Read.det hc₃ (.base rfl rfl)
        have hcty : y.IsContentContainer := (hwy.isContentContainer_cons).mp hct'
        obtain ⟨y₂, hy₂, hrest⟩ := (show Read root (Q₀ ++ e :: W) _ from hrK).split
        obtain rfl := Read.det hy hy₂
        obtain ⟨c₄, hc₄, hcK⟩ := Read.cons_iff.mp hrest
        obtain rfl := Option.some.inj (hc₄.symm.trans hyc₀)
        have hu₀ : Read c₄ (W ++ .field j :: U) u' :=
          hcK.append (Read.cons_iff.mpr ⟨v, hKc, hvu⟩)
        have hvis₀ : root.VisibleAlong Q₀ :=
          (Write.visibleAlong_iff hw Q₀ fun e' S h' => by
            have := congrArg List.length h'
            simp at this).mp hvis
        obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := hp x root Q₀ e (W ++ .field j :: U) y c₄
          u' hmem₀ hvis₀ hy hcty hyc₀ hu₀ (by simpa using hffQ) hmb hob
        by_cases hstrict : ∃ e' S', R₁ = W ++ e' :: S'
        · obtain ⟨e', S', rfl⟩ := hstrict
          simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
            List.cons.injEq] at hR
          obtain ⟨rfl, hU⟩ := hR
          obtain ⟨m, hm, hmS⟩ := Read.split hw₁
          obtain rfl := Read.det hm hcK
          obtain ⟨v₁, hv₁, hv₁S⟩ := Read.cons_iff.mp hmS
          obtain rfl := Option.some.inj (hv₁.symm.trans hKc)
          obtain ⟨S'', w', ⟨R₂', hR₂'⟩, hw', hf'⟩ := hcov S' w Α inside ⟨R₂, hU.symm⟩ hv₁S hf
          exact ⟨W ++ .field j :: S'', R₂', w', by simp [← hR₂'],
            hwc.readback.append (Read.cons_iff.mpr ⟨v', hK'c, hw'⟩), hf'⟩
        · obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc
            (fun e' S h' => hstrict ⟨e', S, by
              simp only [List.append_assoc, List.cons_append] at h'
              exact (List.cons.inj (List.append_cancel_left h')).2⟩)
            (hy.append (Read.cons_iff.mpr ⟨c₄, hyc₀, hw₁⟩)) hf
          obtain ⟨R₂', hR₂'⟩ : ∃ R₂', W ++ .field j :: T' = R₁ ++ R₂' := by
            rcases List.append_eq_append_iff.mp hR with ⟨a', hR₁, -⟩ | ⟨c₅, hW, -⟩
            · cases a' with
              | nil => exact ⟨.field j :: T', by rw [hR₁, List.append_nil]⟩
              | cons e' S' => exact absurd ⟨e', S', hR₁⟩ hstrict
            · exact ⟨c₅ ++ .field j :: T', by rw [hW, List.append_assoc]⟩
          exact ⟨R₁, R₂', w', hR₂', hw', Α, inside, hf'⟩

/-- **The covers of the tracked nodes across the write, along a loan spine, of a wrapper over the
    kept node** (round m295B; the ARL leaf and the ARL-LIFT node `SL(…SL(ARL(c)))`): the written
    node `nd` reads the replaced node `c` at `E` (`hE`), every other node of `nd` has no hard
    initial lifetime (`hwrap`), and a forget-free path through `E` is one in `c` (`hEff`). A node
    off the written path keeps its covers (`Value.forgettable_branch_lsp`); a crossed node has no
    tracked hard initial lifetime (`hcrossF`); a node of `c` moves from `P ++ T` to
    `P ++ E ++ T`, and a cover of it above `P` descends to `c`
    (`Value.forgettable_descend_lsp_m105A`), which is then a cover at `P ++ E`. -/
theorem Value.insertWrap_trackedNodes_m295B {G : BC.LftCtx} {F : Finset Lifetime}
    {f c nd f' : Value} {P E : PathElems} (hD : D.WellFormed) (hwfv : f.WeakWellFormed D Δ)
    (hP : f.LoanSpineAlong false P) (hrc : Read f P c) (hwP : Write f P nd f')
    (hE : Read nd E c) (hEff : ∀ T, nd.ForgetFreeAlong (E ++ T) → c.ForgetFreeAlong T)
    (hwrap : ∀ S u, Read nd S u → (∃ T, S = E ++ T) ∨ u.hardInitLfts = ∅)
    (hcrossF : ∀ P' S y, P = P' ++ S → S ≠ [] → Read f P' y → f.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ F) :
    ∀ {T' : PathElems} {u : Value}, Read f' T' u → f'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ U, Read f U u ∧ f.ForgetFreeAlong U ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: U →
          Read f R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁' <+: T' ∧ Read f' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC := by
  intro T' u hu hff hob _
  rcases Write.read_cases hwP hu with ⟨⟨hPT, hTP⟩, hx⟩ | ⟨S, rfl, hnS⟩ |
    ⟨S, hPS, hSne, x, hx, hwx⟩
  · have hffs : f.ForgetFreeAlong T' :=
      Write.forgetFreeAlong_back_above hwP (fun e S h' => hPT ⟨e :: S, h'.symm⟩) hff
    refine ⟨T', hx, hffs, ?_⟩
    intro R₁ w Α inside hR hw₁ hf
    by_cases hRP : R₁ <+: P
    · obtain ⟨Pr, rfl⟩ := hRP
      obtain ⟨Tr, rfl⟩ := hR
      obtain ⟨w₀, w₀', hw₀, hwT, hwR⟩ := Write.split hwP
      obtain rfl := Read.det hw₀ hw₁
      obtain ⟨m, hm, hmT⟩ := Read.split hx
      obtain rfl := Read.det hm hw₁
      obtain ⟨R, w', -, hRT, -, hr', hcov⟩ := Value.forgettable_branch_lsp hD Pr
        (Value.LoanSpineAlong.read_suffix R₁ hP hw₁) (hwfv.read hw₁) hwT hmT
        (fun h' => hPT ((List.prefix_append_right_inj R₁).mpr h'))
        (fun h' => hTP ((List.prefix_append_right_inj R₁).mpr h')) hf
      exact ⟨R₁ ++ R, w', (List.prefix_append_right_inj R₁).mpr hRT,
        hwR.readback.append hr', hcov⟩
    · have hPR : ¬ P <+: R₁ := fun h' => hPT (h'.trans hR)
      exact ⟨R₁, w, hR, (Write.read_disjoint_value hwP ⟨hPR, hRP⟩).mpr hw₁, Α, inside, hf⟩
  · rcases hwrap S u hnS with ⟨T, rfl⟩ | h0
    · have hcu : Read c T u := by
        obtain ⟨m, hm, hmT⟩ := Read.split hnS
        obtain rfl := Read.det hm hE
        exact hmT
      have hffP : f.ForgetFreeAlong P :=
        Write.forgetFreeAlong_back_above hwP (fun e S h' => by
          have := congrArg List.length h'
          simp at this) hff.of_append
      have hffc : c.ForgetFreeAlong T :=
        hEff T (Value.forgetFreeAlong_append_read hff hwP.readback)
      refine ⟨P ++ T, hrc.append hcu, hffP.append fun w hw => (Read.det hw hrc) ▸ hffc, ?_⟩
      intro R₁ w Α inside hR hw₁ hf
      rcases List.prefix_or_prefix_of_prefix hR (List.prefix_append P T) with hRP | hPR
      · obtain ⟨S₁, hS₁⟩ := hRP
        have hrc' : Read f (R₁ ++ S₁) c := hS₁ ▸ hrc
        have hsp : f.LoanSpineAlong false (R₁ ++ S₁) := hS₁ ▸ hP
        obtain ⟨m, hm, hmS⟩ := Read.split hrc'
        obtain rfl := Read.det hm hw₁
        obtain ⟨Α', inside', hfc⟩ := Value.forgettable_descend_lsp_m105A hD S₁
          (Value.LoanSpineAlong.read_suffix R₁ hsp hw₁) (hwfv.read hw₁) hmS hf
        exact ⟨P ++ E, c, (List.prefix_append_right_inj P).mpr (List.prefix_append E T),
          hwP.readback.append hE, Α', inside', hfc⟩
      · obtain ⟨R₂, rfl⟩ := hPR
        have hR₂ : R₂ <+: T := (List.prefix_append_right_inj P).mp hR
        obtain ⟨m, hm, hmR⟩ := Read.split hw₁
        obtain rfl := Read.det hm hrc
        exact ⟨P ++ (E ++ R₂), w, (List.prefix_append_right_inj P).mpr
          ((List.prefix_append_right_inj E).mpr hR₂),
          hwP.readback.append (hE.append hmR), Α, inside, hf⟩
    · exfalso
      obtain ⟨a, ha, -⟩ := hob
      rw [h0] at ha
      exact absurd ha (Finset.notMem_empty a)
  · exfalso
    obtain ⟨a, ha, haF⟩ := hob
    obtain ⟨e, S', rfl⟩ : ∃ e S', S = e :: S' := by
      cases S with
      | nil => exact absurd rfl hSne
      | cons e S' => exact ⟨e, S', rfl⟩
    have hffs : f.ForgetFreeAlong T' :=
      Write.forgetFreeAlong_back_above hwP (fun e₁ S₁ h' => by
        have hl := congrArg List.length h'
        rw [hPS] at hl
        simp only [List.length_append, List.length_cons] at hl
        omega) hff
    rw [Write.hardInitLfts_cons hwx] at ha
    exact hcrossF T' (e :: S') x hPS (List.cons_ne_nil _ _) hx hffs a ha haF

/-- **`Env.RevealCarry` across the write of a wrapper over the kept node along a loan spine of a
    folded value's field** (round m295B; `Value.insertWrap_trackedNodes_m295B` through
    `Env.RevealPayload.fieldRewriteMoved_m295B`): the crossed nodes are asked untracked at the
    depths whose outer frames hold the binding only. -/
theorem Env.RevealCarry.insertWrap_lsp_m295B {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P E : PathElems} {c nd f' : Value} (hD : D.WellFormed)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f')
    (hE : Read nd E c) (hEff : ∀ T, nd.ForgetFreeAlong (E ++ T) → c.ForgetFreeAlong T)
    (hwrap : ∀ S u, Read nd S u → (∃ T, S = E ++ T) ∨ u.hardInitLfts = ∅)
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcrossF : ∀ (d : Nat), Env.outOffset (d + 1) Ω ≤ p → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ L d) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw (by rw [hW]; exact BC.Ctx.Le.refl _)
    fun d F π' hF hp' _ hr' hw' hp => by
      by_cases hlt : π'.pos < (Env.outFrames^[d] Ω).curFrame.bindings.length
      · obtain ⟨_, _, hΩ⟩ := hw'
        refine hp.of_outFrames_eq ?_
        rw [hΩ]
        exact Env.outFrames_update_of_lt _ _ _ hlt
      · have hge : Env.outOffset (d + 1) Ω ≤ p := by
          rw [Env.outOffset_succ_iterate]
          have := hp'
          simp only at this
          omega
        exact Env.RevealPayload.envWrite hr' hw' fun _ _ hl hrd hwr =>
          Env.RevealPayload.fieldRewriteMoved_m295B hk hp hl hrd hwr
            (Value.insertWrap_trackedNodes_m295B hD hwfv hP hrc hwP hE hEff hwrap
              fun P' S y hS hSn hy hff a ha haF =>
                hcrossF d hge P' S y hS hSn hy hff a ha (hF haF))

end Call

/-- **The ARL-LIFT node `SL(…SL(ARL(c)))` is a wrapper over `c`** (round m295B): it reads `c` at
    `loan^(|L| + 1)`, a forget-free path through it is one in `c`, and its other nodes (the shared
    loans and the ARL) have no hard initial lifetime. -/
theorem Value.shrWrapArl_wrap_m295B (α' β' : Option Lifetime) (τ_p' τ_c' X : BC.Ty) (c : Value) :
    ∀ Ls : List (LoanId × Option Lifetime),
      Read (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X c))
        (List.replicate (Ls.length + 1) .loan) c ∧
      (∀ T, (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X c)).ForgetFreeAlong
        (List.replicate (Ls.length + 1) .loan ++ T) → c.ForgetFreeAlong T) ∧
      (∀ S u, Read (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X c)) S u →
        (∃ T, S = List.replicate (Ls.length + 1) .loan ++ T) ∨ u.hardInitLfts = ∅)
  | [] => by
      refine ⟨Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩, fun T h => h.2 c rfl, fun S u hr => ?_⟩
      cases S with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          exact .inr (by simp [Value.shrWrap_m117C, Value.hardInitLfts])
      | cons e T =>
          obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
          cases e with
          | loan => exact .inl ⟨T, rfl⟩
          | var | deref | bot | cycle | field | ifThenElse =>
              simp [Value.shrWrap_m117C, Value.childAt] at hd
  | (ℓ, γ) :: Ls => by
      obtain ⟨ih₁, ih₂, ih₃⟩ := Value.shrWrapArl_wrap_m295B α' β' τ_p' τ_c' X c Ls
      refine ⟨Read.cons_iff.mpr ⟨_, rfl, ih₁⟩, fun T h => ih₂ T (h.2 _ rfl), fun S u hr => ?_⟩
      cases S with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          exact .inr (by simp [Value.shrWrap_m117C, Value.hardInitLfts])
      | cons e T =>
          obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hd
              subst hd
              rcases ih₃ T u hdT with ⟨T', rfl⟩ | h0
              · exact .inl ⟨T', rfl⟩
              · exact .inr h0
          | var | deref | bot | cycle | field | ifThenElse =>
              simp [Value.shrWrap_m117C, Value.childAt] at hd

/-! ### The three leaf nodes are forgettability sources -/

/-- No path below a `⊥(some c)` is forget-free. -/
theorem Value.bot_src_m295B (c : Value) (τ_b : BC.Ty) :
    ∀ e T u, Read (Value.bot (some c) τ_b) (e :: T) u →
      ¬ (Value.bot (some c) τ_b).ForgetFreeAlong (e :: T) := by
  intro e T u hr hff
  obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
  cases e with
  | bot => exact absurd hff.1 (by simp [Value.forgetSourceAt])
  | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hd

/-- No path below a `VML` is forget-free. -/
theorem Value.vml_src_m295B (ρ ρ' : Lifetime) (c : Value) (τ_N : BC.Ty) (τs : List BC.Ty) :
    ∀ e T u, Read (Value.virtualMutLoan ρ ρ' c τ_N τs) (e :: T) u →
      ¬ (Value.virtualMutLoan ρ ρ' c τ_N τs).ForgetFreeAlong (e :: T) := by
  intro e T u hr hff
  obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
  cases e with
  | loan => exact absurd hff.1 (by simp [Value.forgetSourceAt])
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hd

/-- No path below an `RL(false)` is forget-free. -/
theorem Value.resFalse_src_m295B (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
    (τs_l : List BC.Ty) :
    ∀ e T u, Read (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (e :: T) u →
      ¬ (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).ForgetFreeAlong (e :: T) := by
  intro e T u hr hff
  obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
  cases e with
  | loan => exact absurd hff.1 (by simp [Value.forgetSourceAt])
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hd

end BorrowCheck.LLBCA

end
