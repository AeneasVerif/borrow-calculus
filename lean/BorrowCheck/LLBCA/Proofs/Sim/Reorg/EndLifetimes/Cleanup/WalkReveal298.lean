module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkReveal295

/-!
# The covers across every walk write and ARL-LIFT step, chains included (round m298B)

The row `Env.WalkOpen.walkCarry_m139A` owes the `reveal` component (`Call.Env.RevealCarry`) of the
caller kill carry across a walk write step (`Env.PostWalkStepW`) or an ARL-LIFT step
(`Env.PostWalkStepAL_m140D`). Round m295B proved it for a DIRECT leaf (no chain) inside the envelope
`Env.WalkRevealGood_m295B`. This file proves it for every write step, chains included, and every
ARL-LIFT step, from RES-L (`Env.WalkResL_m298B`) and the step clause
`Env.WalkLeafUnburied_m298B`, unless the leaf is a VML whose `ρ` is tracked
(`Env.WalkVmlTracked_m298B`).

* `Call.Value.TrackedCovers_m298B G F v v'`: every tracked node of `v'` (forget-free, a hard initial
  lifetime in `F`, not a mutable borrow) is a node of `v` (at a possibly different path), and each of
  its covers in `v` (a forgettable ancestor-or-self, typed in `G`) has a counterpart in `v'` above
  the node. It is the hypothesis `hfield` of `Env.RevealPayload.fieldRewriteMoved_m295B`.
* The kit: a forgettability-source leaf (`.ofSrc`), a wrapper over the kept node (`.ofWrap`), a
  write along a loan spine (`.spine`), and the raise of a folded value whose field is rewritten
  (`.raise`). The last one is the **context-split descent through a fold** (item 3 of
  `reports/bc3-wB-m295.md`): the fold is well formed in the walk's context `Ξw` (`Env.hctx Γ Ω`),
  the covers are typed in the thawed context `G` (`Env.hctx Γ.thaw Ω`), and the field typing is
  carried from `Ξw` to `G` by `BC.Subtype.mono` (`BC.Ctx.Le Ξw G`, `Env.hctx_le_thaw`) —
  `Value.WellFormed.mono` is not needed (it cannot shrink the frozen set).
* `Call.Value.RaiseWrap.trackedCovers_m298B` (any chain), `Call.Value.RaiseWrap.fieldCovers_m298B`
  (the anchor's field, its header unchanged).
* `Env.PostWalkStepW.revealCarry_m298B`, `Env.PostWalkStepAL_m140D.revealCarry_m298B`.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Folded spines -/

/-- **On a folded spine only a live reservation has a hard initial lifetime** (round m298B; the
    folded-spine form of `Value.LoanSpineAlong.hardInitLfts_m83I`): the nodes a folded spine passes
    strictly above its end are boxes, tuples, mutable borrows, ADT values, fake and shared loans,
    live reservations, activated loans and borrows, and conditionals. -/
theorem Value.FoldedSpineAlong.hardInitLfts_m298B {v y : Value} {P' S : PathElems}
    (hP : v.FoldedSpineAlong (P' ++ S)) (hS : S ≠ []) (hy : Read v P' y) :
    ∀ a ∈ y.hardInitLfts, ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
      (c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty), y = .resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f τs ∧
      (a = α₀ ∨ a = β₀) := by
  intro a ha
  have hyS : y.FoldedSpineAlong S := ((Value.FoldedSpineAlong.append_iff_tuD hy).mp hP).2
  obtain ⟨e, S', rfl⟩ : ∃ e S', S = e :: S' := by
    cases S with
    | nil => exact absurd rfl hS
    | cons e S' => exact ⟨e, S', rfl⟩
  cases y with
  | resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs =>
      cases res with
      | true =>
          simp only [Value.hardInitLfts, if_true, Finset.mem_insert, Finset.mem_singleton] at ha
          exact ⟨ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, τs, rfl, ha⟩
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hyS
  | mutLoan | virtualMutLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hyS
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
    | activatedResLoan | box | adt | variants | bot | fnPtr | ifThenElse =>
      simp [Value.hardInitLfts] at ha

/-- A folded spine crosses no forgettability source. -/
theorem Value.FoldedSpineAlong.forgetFree_m298B :
    ∀ {P : PathElems} {v : Value}, v.FoldedSpineAlong P → v.ForgetFreeAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      obtain ⟨hs, c, hc, hP⟩ := Value.foldedSpineAlong_cons_iff.mp h
      refine ⟨?_, fun c' hc' => ?_⟩
      · cases v with
        | resLoan res =>
            cases res with
            | true =>
                cases e with
                | var | deref | loan | cycle | bot | field | ifThenElse => rfl
            | false =>
                cases e with
                | loan => simp [Value.FoldedSpineAlong] at h
                | var | deref | cycle | bot | field | ifThenElse => rfl
        | bot o τ =>
            cases e with
            | bot => simp [Value.FoldedSpineAlong] at h
            | var | deref | loan | cycle | field | ifThenElse =>
                cases o with
                | none => rfl
                | some => rfl
        | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
            cases e with
            | bot => simp [Value.FoldedSpineAlong] at h
            | var | deref | loan | cycle | field | ifThenElse =>
                cases o with
                | none => rfl
                | some => rfl
        | cyclicResLoan | virtualMutLoan =>
            cases e with
            | loan => simp [Value.FoldedSpineAlong] at h
            | var | deref | cycle | bot | field | ifThenElse => rfl
        | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
          | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
          | cyclicResBorrow | activatedResLoan | box | adt | variants | fnPtr | ifThenElse =>
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      · rw [hc] at hc'
        cases hc'
        exact Value.FoldedSpineAlong.forgetFree_m298B hP

namespace Call

variable {Δ : TyVarCtx}

/-! ### The tracked covers between two values -/

/-- Proof-only (round m298B): **the covers of the tracked nodes of `v'` come from `v`**: a node of
    `v'` on a forget-free path with a hard initial lifetime in `F` (not a mutable borrow) is a node
    of `v` on a forget-free path, and each forgettable ancestor-or-self of it in `v` (typed in `G`)
    has a forgettable counterpart above it in `v'`. The hypothesis `hfield` of
    `Env.RevealPayload.fieldRewriteMoved_m295B`. -/
def Value.TrackedCovers_m298B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx)
    (F : Finset Lifetime) (v v' : Value) : Prop :=
  ∀ (T' : PathElems) (u : Value), Read v' T' u → v'.ForgetFreeAlong T' →
    (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ∃ U, Read v U u ∧ v.ForgetFreeAlong U ∧
      ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: U →
        Read v R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
        ∃ R₁' w', R₁' <+: T' ∧ Read v' R₁' w' ∧
          ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC

/-- **A forgettability-source leaf with untracked hard initial lifetimes** (`⊥(some c)`, `VML`,
    `RL(false)`): its only forget-free node is itself, which is not tracked. -/
theorem Value.TrackedCovers_m298B.ofSrc {G : BC.LftCtx} {F : Finset Lifetime} {c nd : Value}
    (hhard : ∀ a ∈ nd.hardInitLfts, a ∉ F)
    (hsrc : ∀ e T u, Read nd (e :: T) u → ¬ nd.ForgetFreeAlong (e :: T)) :
    Value.TrackedCovers_m298B D Δ G F c nd := by
  intro T' u hu hff hob _
  exfalso
  obtain ⟨a, ha, haF⟩ := hob
  cases T' with
  | nil =>
      obtain rfl := Read.det hu (.base rfl rfl)
      exact hhard a ha haF
  | cons e T => exact hsrc e T u hu hff

/-- **A wrapper over the kept node** (the ARL leaf, the ARL-LIFT node `SL(…SL(ARL(c)))`): the
    written node `nd` reads `c` at `E`, a forget-free path through `E` is one in `c`, and every
    other node of `nd` has no hard initial lifetime. A node of `c` moves from `T` to `E ++ T`, and
    so do its covers. -/
theorem Value.TrackedCovers_m298B.ofWrap {G : BC.LftCtx} {F : Finset Lifetime} {c nd : Value}
    {E : PathElems} (hE : Read nd E c)
    (hEff : ∀ T, nd.ForgetFreeAlong (E ++ T) → c.ForgetFreeAlong T)
    (hwrap : ∀ S u, Read nd S u → (∃ T, S = E ++ T) ∨ u.hardInitLfts = ∅) :
    Value.TrackedCovers_m298B D Δ G F c nd := by
  intro T' u hu hff hob _
  rcases hwrap T' u hu with ⟨T, rfl⟩ | h0
  · have hcu : Read c T u := by
      obtain ⟨m, hm, hmT⟩ := Read.split hu
      obtain rfl := Read.det hm hE
      exact hmT
    refine ⟨T, hcu, hEff T hff, fun R₁ w Α inside hR hw₁ hf => ?_⟩
    exact ⟨E ++ R₁, w, (List.prefix_append_right_inj E).mpr hR, hE.append hw₁, Α, inside, hf⟩
  · exfalso
    obtain ⟨a, ha, -⟩ := hob
    rw [h0] at ha
    exact absurd ha (Finset.notMem_empty a)

/-- **A write along a loan spine** (round m298B; m295B's `Value.insertWrap_trackedNodes_m295B`
    with any inner rewrite `c ↦ nd` whose tracked covers come from `c`): a node off the written
    path keeps its covers (`Value.forgettable_branch_lsp`); a crossed node has no tracked hard
    initial lifetime (`hcrossF`); a node at or below the written path is one of `nd`, hence one of
    `c` (`hin`), and a cover of it above the written path descends to `c`
    (`Value.forgettable_descend_lsp_m105A`), which `hin` then maps into `nd`. -/
theorem Value.TrackedCovers_m298B.spine {G : BC.LftCtx} {F : Finset Lifetime}
    {f c nd f' : Value} {P : PathElems} (hD : D.WellFormed) (hwfv : f.WeakWellFormed D Δ)
    (hP : f.LoanSpineAlong false P) (hrc : Read f P c) (hwP : Write f P nd f')
    (hin : Value.TrackedCovers_m298B D Δ G F c nd)
    (hcrossF : ∀ P' S y, P = P' ++ S → S ≠ [] → Read f P' y → f.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ F) :
    Value.TrackedCovers_m298B D Δ G F f f' := by
  intro T' u hu hff hob hmb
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
  · have hffS : nd.ForgetFreeAlong S := Value.forgetFreeAlong_append_read hff hwP.readback
    obtain ⟨U, hcu, hffc, hcov⟩ := hin _ _ hnS hffS hob hmb
    have hffP : f.ForgetFreeAlong P :=
      Write.forgetFreeAlong_back_above hwP (fun e S h' => by
        have := congrArg List.length h'
        simp at this) hff.of_append
    refine ⟨P ++ U, hrc.append hcu, hffP.append fun w hw => (Read.det hw hrc) ▸ hffc, ?_⟩
    intro R₁ w Α inside hR hw₁ hf
    rcases List.prefix_or_prefix_of_prefix hR (List.prefix_append P U) with hRP | hPR
    · obtain ⟨S₁, hS₁⟩ := hRP
      have hrc' : Read f (R₁ ++ S₁) c := hS₁ ▸ hrc
      have hsp : f.LoanSpineAlong false (R₁ ++ S₁) := hS₁ ▸ hP
      obtain ⟨m, hm, hmS⟩ := Read.split hrc'
      obtain rfl := Read.det hm hw₁
      obtain ⟨Α', inside', hfc⟩ := Value.forgettable_descend_lsp_m105A hD S₁
        (Value.LoanSpineAlong.read_suffix R₁ hsp hw₁) (hwfv.read hw₁) hmS hf
      obtain ⟨R', w', hR', hw', hf'⟩ := hcov [] c Α' inside' List.nil_prefix (.base rfl rfl) hfc
      exact ⟨P ++ R', w', (List.prefix_append_right_inj P).mpr hR',
        hwP.readback.append hw', hf'⟩
    · obtain ⟨R₂, rfl⟩ := hPR
      have hR₂ : R₂ <+: U := (List.prefix_append_right_inj P).mp hR
      obtain ⟨m, hm, hmR⟩ := Read.split hw₁
      obtain rfl := Read.det hm hrc
      obtain ⟨R', w', hR', hw', hf'⟩ := hcov R₂ w Α inside hR₂ hmR hf
      exact ⟨P ++ R', w', (List.prefix_append_right_inj P).mpr hR',
        hwP.readback.append hw', hf'⟩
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

/-- **The context-split descent into a field of a folded value** (round m298B, item 3 of
    `reports/bc3-wB-m295.md`): a folded value well formed in `Ξw` whose BC view is forgettable in a
    weaker context `G` has every field forgettable in `G` — the field typing of local
    well-formedness is carried from `Ξw` to `G` (`BC.Subtype.mono`), where Forgettable-Subtype
    carries the forgettability of the declared field type down (the folded case of
    `Value.IsContentContainer.forgettable_child`, whose well-formedness and forgettability share one
    context). -/
theorem Value.forgettable_foldField_m298B {Ξw G : BC.LftCtx} (hD : D.WellFormed)
    (hle : BC.Ctx.Le Ξw G) {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {Αw : BC.LftSet}
    {ad : Bool} (hwf : (Value.adt T n false hdr τs vs ηs ζ φ).WellFormed D Δ Ξw Αw ad)
    (hanc : (Value.adt T n false hdr τs vs ηs ζ φ).AnchorsHidden) {j : Nat} {c : Value}
    (hc : vs[j]? = some c) {Α : BC.LftSet} {inside : Bool}
    (hf : BC.Forgettable D Δ.toBC G Α inside (Value.adt T n false hdr τs vs ηs ζ φ).toBC) :
    ∃ Α' inside', BC.Forgettable D Δ.toBC G Α' inside' c.toBC := by
  have hh := hf.forgetHead hD (hwf.weak hD).toBCWF
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
  obtain ⟨rfl, -⟩ := hanc
  obtain ⟨T_d, hT, hcn, -, -, -, -, -, hlen, -, hty, -⟩ := hwf
  cases hdr with
  | none => exact absurd (hcn.mpr rfl) Bool.false_ne_true
  | some hd =>
      obtain ⟨αs, θ₀⟩ := hd
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
        at hlen hty
      have hk' : j < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
      have hfield := hty trivial j hk hk'
      simp only [Value.toBC, BC.ForgetHead] at hh
      have hft := hh T_d hT n (ηs.map some) _
        (by
          have hαs : List.map BC.LftVar.toFree? (αs.map BC.LftVar.ofOpt) = αs := by
            simp [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt]
          rw [coeLft_eq_map, hαs]
          exact List.getElem_mem hk')
      have hft' : BC.Forgettable D Δ.toBC G Αw true
          (T_d.fieldTypesExists n αs τs (ηs.map some))[j] := by
        cases inside with
        | false => exact (hft.to_inside (inside := true)).change_alpha_inside
        | true => exact hft.change_alpha_inside
      exact ⟨Αw, true, BC.Forgettable.of_subtypeRecCS (BC.Subtype.mono hle hfield) hft'⟩

/-- **The raise of a folded value whose field `k` is rewritten** (round m298B, item 3 of
    `reports/bc3-wB-m295.md`): `K` well formed in `Ξw`, its header raised (`τs ↦ τs'`), its field
    `k` rewritten with tracked covers (`hin`). A tracked node of `K'` lies in a field; in field `k`
    it comes from `hin`, in another field it is unchanged. A cover AT `K` (whose BC view the raise
    changes) descends into the field by `Value.forgettable_foldField_m298B` (context split); a cover
    in a field is one of the field. -/
theorem Value.TrackedCovers_m298B.raise {Ξw G : BC.LftCtx} {F : Finset Lifetime}
    (hD : D.WellFormed) (hle : BC.Ctx.Le Ξw G) {T : String} {n : Nat} {hdr : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {f' : Value} {Αw : BC.LftSet} {ad : Bool}
    (hwf : (Value.adt T n false hdr τs vs ηs ζ φ).WellFormed D Δ Ξw Αw ad)
    (hanc : (Value.adt T n false hdr τs vs ηs ζ φ).AnchorsHidden)
    (hin : Value.TrackedCovers_m298B D Δ G F vs[k] f') :
    Value.TrackedCovers_m298B D Δ G F (.adt T n false hdr τs vs ηs ζ φ)
      (.adt T n false hdr τs' (vs.set k f') ηs ζ φ) := by
  intro T' u hu hff hob hmb
  cases T' with
  | nil =>
      exfalso
      obtain rfl := Read.det hu (.base rfl rfl)
      obtain ⟨a, ha, -⟩ := hob
      simp [Value.hardInitLfts] at ha
  | cons e T₁ =>
      obtain ⟨c', hc', hu₁⟩ := Read.cons_iff.mp hu
      cases e with
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc'
      | field j =>
          have hc'' : (vs.set k f')[j]? = some c' := hc'
          have hfs : (Value.adt T n false hdr τs vs ηs ζ φ).forgetSourceAt (.field j) = none := by
            simp [Value.forgetSourceAt]
          have hff₁ : c'.ForgetFreeAlong T₁ := hff.2 c' hc'
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem?_set_self hk, Option.some.injEq] at hc''
            subst hc''
            obtain ⟨U, hcu, hffc, hcov⟩ := hin _ _ hu₁ hff₁ hob hmb
            have hKc : (Value.adt T n false hdr τs vs ηs ζ φ).childAt (.field j) = some vs[j] := by
              simp [Value.childAt, hk]
            refine ⟨.field j :: U, Read.cons_iff.mpr ⟨vs[j], hKc, hcu⟩,
              ⟨hfs, fun d hd => by
                rw [hKc] at hd
                cases hd
                exact hffc⟩, ?_⟩
            intro R₁ w Α inside hR hw₁ hf
            cases R₁ with
            | nil =>
                obtain rfl := Read.det hw₁ (.base rfl rfl)
                obtain ⟨Α', inside', hfk⟩ := Value.forgettable_foldField_m298B hD hle hwf hanc
                  (List.getElem?_eq_getElem hk) hf
                obtain ⟨R', w', hR', hw', hf'⟩ := hcov [] vs[j] Α' inside' List.nil_prefix
                  (.base rfl rfl) hfk
                exact ⟨.field j :: R', w', List.cons_prefix_cons.mpr ⟨rfl, hR'⟩,
                  Read.cons_iff.mpr ⟨_, hc', hw'⟩, hf'⟩
            | cons e₁ R₂ =>
                obtain ⟨rfl, hR₂⟩ := List.cons_prefix_cons.mp hR
                obtain ⟨d, hd, hdR⟩ := Read.cons_iff.mp hw₁
                rw [hKc] at hd
                cases hd
                obtain ⟨R', w', hR', hw', hf'⟩ := hcov R₂ w Α inside hR₂ hdR hf
                exact ⟨.field j :: R', w', List.cons_prefix_cons.mpr ⟨rfl, hR'⟩,
                  Read.cons_iff.mpr ⟨_, hc', hw'⟩, hf'⟩
          · rw [List.getElem?_set_ne (Ne.symm hjk)] at hc''
            have hKc : (Value.adt T n false hdr τs vs ηs ζ φ).childAt (.field j) = some c' := hc''
            refine ⟨.field j :: T₁, Read.cons_iff.mpr ⟨c', hKc, hu₁⟩,
              ⟨hfs, fun d hd => by
                rw [hKc] at hd
                cases hd
                exact hff₁⟩, ?_⟩
            intro R₁ w Α inside hR hw₁ hf
            cases R₁ with
            | nil =>
                obtain rfl := Read.det hw₁ (.base rfl rfl)
                obtain ⟨Α', inside', hfk⟩ := Value.forgettable_foldField_m298B hD hle hwf hanc
                  hc'' hf
                exact ⟨[.field j], c', List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
                  Read.cons_iff.mpr ⟨_, hc', .base rfl rfl⟩, Α', inside', hfk⟩
            | cons e₁ R₂ =>
                obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp hR
                obtain ⟨d, hd, hdR⟩ := Read.cons_iff.mp hw₁
                rw [hKc] at hd
                cases hd
                exact ⟨.field j :: R₂, w, hR, Read.cons_iff.mpr ⟨_, hc', hdR⟩, Α, inside, hf⟩

/-! ### The crossed nodes of a path -/

/-- Proof-only (round m298B): **no node crossed by `P` in `v` has a hard initial lifetime in `F`**:
    a node read at a strict prefix of `P` on a forget-free path. -/
def Value.CrossUntracked_m298B (F : Finset Lifetime) (v : Value) (P : PathElems) : Prop :=
  ∀ Q S x, P = Q ++ S → S ≠ [] → Read v Q x → v.ForgetFreeAlong Q →
    ∀ a ∈ x.hardInitLfts, a ∉ F

/-- The crossed nodes below a node `x'` read at `Q₀` on a forget-free path. -/
theorem Value.CrossUntracked_m298B.lift {F : Finset Lifetime} {v x' : Value} {Q₀ P : PathElems}
    (h : Value.CrossUntracked_m298B F v (Q₀ ++ P)) (hr : Read v Q₀ x')
    (hff : v.ForgetFreeAlong Q₀) : Value.CrossUntracked_m298B F x' P :=
  fun Q S x hP hS hx hffx => h (Q₀ ++ Q) S x (by rw [hP, List.append_assoc]) hS (hr.append hx)
    (hff.append fun w hw => (Read.det hw hr) ▸ hffx)

/-- The crossed nodes of a prefix of the path. -/
theorem Value.CrossUntracked_m298B.prefix {F : Finset Lifetime} {v : Value} {P X : PathElems}
    (h : Value.CrossUntracked_m298B F v (P ++ X)) : Value.CrossUntracked_m298B F v P :=
  fun Q S x hP hS => h Q (S ++ X) x (by rw [hP, List.append_assoc]) (by simp [hS])

/-! ### The raise of a walk step -/

/-- The field `k` of an ADT value. -/
theorem Value.read_adtField_m298B {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) : Read (Value.adt T n cons hdr τs vs ηs ζ φ) [.field k] vs[k] :=
  Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩

/-- A field of a folded value is not a forgettability source. -/
theorem Value.ffa_adtField_m298B {T : String} {n : Nat} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (k : Nat) : (Value.adt T n false hdr τs vs ηs ζ φ).ForgetFreeAlong [.field k] :=
  ⟨by simp [Value.forgetSourceAt], fun _ _ => trivial⟩

/-- **A walk raise's path is a folded spine of the anchor** (m294A's
    `Value.RaiseWrap.foldedSpine_m294A`, restated here to keep the import graph). -/
theorem Value.RaiseWrap.foldedSpine_m298B {Γr : BC.LftCtx} {Α : BC.LftSet} {K K' c : Value}
    {P : PathElems} {lf : Value.WrapLeaf} (h : LLBCA.Value.RaiseWrap D Δ Γr Α K K' P c lf) :
    K.FoldedSpineAlong P := by
  induction h with
  | leafBot hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | leafVml hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | leafRes hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | leafArl hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | step hk _ _ _ _ hR hrK _ _ _ _ _ ih =>
      exact ⟨_, List.getElem?_eq_getElem hk, (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
        ⟨Value.LoanSpineAlong.foldedSpine _ hR, ih⟩⟩

/-- **A walk raise reads the replaced node at its path.** -/
theorem Value.RaiseWrap.readLeaf_m298B {Γr : BC.LftCtx} {Α : BC.LftSet} {K K' c : Value}
    {P : PathElems} {lf : Value.WrapLeaf} (h : LLBCA.Value.RaiseWrap D Δ Γr Α K K' P c lf) :
    Read K P c := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc =>
      exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrc⟩
  | leafVml hk _ _ _ _ _ hrc =>
      exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrc⟩
  | leafRes hk _ _ _ _ _ hrc =>
      exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrc⟩
  | leafArl hk _ _ _ _ _ hrc =>
      exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrc⟩
  | step hk _ _ _ _ _ hrK _ _ _ _ _ ih =>
      exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrK.append ih⟩

/-- **The node a de-reservation leaf replaces is the live reservation it de-reserves.** -/
theorem Value.RaiseWrap.resLeaf_m298B {Γr : BC.LftCtx} {Α : BC.LftSet} {K K' c : Value}
    {P : PathElems} {lf : Value.WrapLeaf} (h : LLBCA.Value.RaiseWrap D Δ Γr Α K K' P c lf)
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p : BC.Ty} {v_c : Value} {vis : Bool} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Ty} {τs_l : List BC.Ty}
    (hlf : lf = .res ℓ α₀ τ_p v_c vis β₀ β τ_f τs_l) :
    ∃ α, c = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l := by
  induction h with
  | leafBot | leafVml | leafArl => cases hlf
  | @leafRes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α =>
      cases hlf
      exact ⟨α, rfl⟩
  | step _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hlf

/-- **The tracked covers across a walk raise** (round m298B, item 3 of `reports/bc3-wB-m295.md`):
    any chain, any leaf. The leaf node's hard initial lifetimes are untracked (`hleaf`), so are those
    of the nodes the path crosses (`Value.CrossUntracked_m298B`); the anchor is well formed in `Ξw`
    and the covers are typed in `G` above it (`hle`). Each level is a write along a loan spine of a
    field (`Value.TrackedCovers_m298B.spine`) inside a raised fold
    (`Value.TrackedCovers_m298B.raise`). -/
theorem Value.RaiseWrap.trackedCovers_m298B {Γr : BC.LftCtx} {Α : BC.LftSet} {K K' c : Value}
    {P : PathElems} {lf : Value.WrapLeaf} (h : LLBCA.Value.RaiseWrap D Δ Γr Α K K' P c lf)
    (hD : D.WellFormed) {Ξw G : BC.LftCtx} (hle : BC.Ctx.Le Ξw G) {F : Finset Lifetime} :
    (∀ a ∈ (lf.node c).hardInitLfts, a ∉ F) →
    ∀ {Αw : BC.LftSet} {ad : Bool}, K.WellFormed D Δ Ξw Αw ad → K.AnchorsHidden →
      Value.CrossUntracked_m298B F K P → Value.TrackedCovers_m298B D Δ G F K K' := by
  induction h with
  | @leafBot _ _ _ _ _ _ _ vs _ _ _ k hk Pf c _ τ_b _ _ _ _ _ hP hrc hwP =>
      intro hleaf Αw ad hwf hanc hcr
      obtain ⟨_, hwfk⟩ := hwf.read (Value.read_adtField_m298B hk)
      have hcrk : Value.CrossUntracked_m298B F vs[k] (Pf ++ []) :=
        Value.CrossUntracked_m298B.lift (Q₀ := [.field k]) (by simpa using hcr)
          (Value.read_adtField_m298B hk) (Value.ffa_adtField_m298B k)
      exact Value.TrackedCovers_m298B.raise hD hle hk hwf hanc
        (Value.TrackedCovers_m298B.spine hD (hwfk.weak hD) hP hrc hwP
          (Value.TrackedCovers_m298B.ofSrc hleaf (Value.bot_src_m295B c τ_b)) hcrk.prefix)
  | @leafVml _ _ _ _ _ _ _ vs _ _ _ k hk Pf N _ ρ τ_N _ _ _ _ hP hrN hwP =>
      intro hleaf Αw ad hwf hanc hcr
      obtain ⟨_, hwfk⟩ := hwf.read (Value.read_adtField_m298B hk)
      have hcrk : Value.CrossUntracked_m298B F vs[k] (Pf ++ []) :=
        Value.CrossUntracked_m298B.lift (Q₀ := [.field k]) (by simpa using hcr)
          (Value.read_adtField_m298B hk) (Value.ffa_adtField_m298B k)
      exact Value.TrackedCovers_m298B.raise hD hle hk hwf hanc
        (Value.TrackedCovers_m298B.spine hD (hwfk.weak hD) hP hrN hwP
          (Value.TrackedCovers_m298B.ofSrc hleaf (Value.vml_src_m295B ρ ρ N τ_N [])) hcrk.prefix)
  | @leafRes _ _ _ _ _ _ _ vs _ _ _ k hk Pf _ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l _ _ _ _ hP hrc
      hwP =>
      intro hleaf Αw ad hwf hanc hcr
      obtain ⟨_, hwfk⟩ := hwf.read (Value.read_adtField_m298B hk)
      have hcrk : Value.CrossUntracked_m298B F vs[k] (Pf ++ []) :=
        Value.CrossUntracked_m298B.lift (Q₀ := [.field k]) (by simpa using hcr)
          (Value.read_adtField_m298B hk) (Value.ffa_adtField_m298B k)
      exact Value.TrackedCovers_m298B.raise hD hle hk hwf hanc
        (Value.TrackedCovers_m298B.spine hD (hwfk.weak hD) hP hrc hwP
          (Value.TrackedCovers_m298B.ofSrc hleaf (Value.resFalse_src_m295B ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l))
          hcrk.prefix)
  | @leafArl _ _ _ _ _ _ _ vs _ _ _ k hk Pf N _ α' β' τ_p' τ_c' X _ _ _ _ hP hrN hwP =>
      intro _ Αw ad hwf hanc hcr
      obtain ⟨_, hwfk⟩ := hwf.read (Value.read_adtField_m298B hk)
      have hcrk : Value.CrossUntracked_m298B F vs[k] (Pf ++ []) :=
        Value.CrossUntracked_m298B.lift (Q₀ := [.field k]) (by simpa using hcr)
          (Value.read_adtField_m298B hk) (Value.ffa_adtField_m298B k)
      obtain ⟨hE, hEff, hwrap⟩ := Value.shrWrapArl_wrap_m295B α' β' τ_p' τ_c' X N []
      exact Value.TrackedCovers_m298B.raise hD hle hk hwf hanc
        (Value.TrackedCovers_m298B.spine hD (hwfk.weak hD) hP hrN hwP
          (Value.TrackedCovers_m298B.ofWrap hE hEff hwrap) hcrk.prefix)
  | @step _ _ _ _ _ _ _ vs _ _ _ k hk R P₁ K₁ K₁' _ _ _ _ _ _ _ hR hrK₁ _ hwR _ _ _ ih =>
      intro hleaf Αw ad hwf hanc hcr
      obtain ⟨_, hwfk⟩ := hwf.read (Value.read_adtField_m298B hk)
      have hcrk : Value.CrossUntracked_m298B F vs[k] (R ++ P₁) :=
        Value.CrossUntracked_m298B.lift (Q₀ := [.field k]) (by simpa using hcr)
          (Value.read_adtField_m298B hk) (Value.ffa_adtField_m298B k)
      obtain ⟨_, hwf₁⟩ := hwfk.read hrK₁
      obtain ⟨hζ, hvs⟩ := hanc
      have hanc₁ : K₁.AnchorsHidden :=
        Read.anchorsHidden hrK₁ hR.botVml.1 (Values.AnchorsHidden.get hvs k hk)
      have hffR : vs[k].ForgetFreeAlong R :=
        (Value.LoanSpineAlong.foldedSpine R hR).forgetFree_m298B
      exact Value.TrackedCovers_m298B.raise hD hle hk hwf ⟨hζ, hvs⟩
        (Value.TrackedCovers_m298B.spine hD (hwfk.weak hD) hR hrK₁ hwR
          (ih hleaf hwf₁ hanc₁ (hcrk.lift hrK₁ hffR)) hcrk.prefix)

/-- **The tracked covers of the rewritten field of a walk anchor** (round m298B): a walk raise of
    `K` rewrites one field `k` (and raises the header); for every tracked set `F` whose hard
    initial lifetimes the leaf node and the crossed nodes avoid, the field's tracked covers come
    from the old field. -/
theorem Value.RaiseWrap.fieldCovers_m298B {Γr : BC.LftCtx} {Α : BC.LftSet} {T : String} {n : Nat}
    {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {K' c : Value} {P : PathElems} {lf : Value.WrapLeaf}
    (h : LLBCA.Value.RaiseWrap D Δ Γr Α (.adt T n false hdr τs vs ηs ζ φ) K' P c lf)
    (hD : D.WellFormed) {Ξw G : BC.LftCtx} (hle : BC.Ctx.Le Ξw G) {Αw : BC.LftSet} {ad : Bool}
    (hwf : (Value.adt T n false hdr τs vs ηs ζ φ).WellFormed D Δ Ξw Αw ad)
    (hanc : (Value.adt T n false hdr τs vs ηs ζ φ).AnchorsHidden) :
    ∃ (k : Nat) (hk : k < vs.length) (f' : Value) (τs' : List BC.Ty),
      K' = .adt T n false hdr τs' (vs.set k f') ηs ζ φ ∧
      ∀ F : Finset Lifetime, (∀ a ∈ (lf.node c).hardInitLfts, a ∉ F) →
        Value.CrossUntracked_m298B F (.adt T n false hdr τs vs ηs ζ φ) P →
        Value.TrackedCovers_m298B D Δ G F vs[k] f' := by
  have hcross : ∀ {k : Nat} (hk : k < vs.length) {Pf : PathElems} {F : Finset Lifetime},
      Value.CrossUntracked_m298B F (.adt T n false hdr τs vs ηs ζ φ) (.field k :: Pf) →
      Value.CrossUntracked_m298B F vs[k] Pf := fun {_} hk {_} {_} hcr =>
    Value.CrossUntracked_m298B.lift (Q₀ := [.field _]) (by simpa using hcr)
      (Value.read_adtField_m298B hk) (Value.ffa_adtField_m298B _)
  have hwfk : ∀ {k : Nat} (hk : k < vs.length), vs[k].WeakWellFormed D Δ := fun {_} hk => by
    obtain ⟨_, hw⟩ := hwf.read (Value.read_adtField_m298B hk)
    exact hw.weak hD
  cases h with
  | leafBot hk _ _ _ _ hP hrc hwP =>
      refine ⟨_, hk, _, _, rfl, fun F hleaf hcr => ?_⟩
      exact Value.TrackedCovers_m298B.spine hD (hwfk hk) hP hrc hwP
        (Value.TrackedCovers_m298B.ofSrc hleaf (Value.bot_src_m295B _ _)) (hcross hk hcr)
  | leafVml hk _ _ _ _ hP hrN hwP =>
      refine ⟨_, hk, _, _, rfl, fun F hleaf hcr => ?_⟩
      exact Value.TrackedCovers_m298B.spine hD (hwfk hk) hP hrN hwP
        (Value.TrackedCovers_m298B.ofSrc hleaf (Value.vml_src_m295B _ _ _ _ [])) (hcross hk hcr)
  | leafRes hk _ _ _ _ hP hrc hwP =>
      refine ⟨_, hk, _, _, rfl, fun F hleaf hcr => ?_⟩
      exact Value.TrackedCovers_m298B.spine hD (hwfk hk) hP hrc hwP
        (Value.TrackedCovers_m298B.ofSrc hleaf (Value.resFalse_src_m295B _ _ none _ _ _ _ _ _ _)) (hcross hk hcr)
  | leafArl hk _ _ _ _ hP hrN hwP =>
      refine ⟨_, hk, _, _, rfl, fun F _ hcr => ?_⟩
      obtain ⟨hE, hEff, hwrap⟩ := Value.shrWrapArl_wrap_m295B _ _ _ _ _ _ []
      exact Value.TrackedCovers_m298B.spine hD (hwfk hk) hP hrN hwP (Value.TrackedCovers_m298B.ofWrap hE hEff hwrap)
        (hcross hk hcr)
  | @step _ _ _ _ _ _ _ _ _ _ _ k hk R P₁ K₁ _ _ _ _ _ _ _ _ hR hrK₁ hrw hwR =>
      refine ⟨_, hk, _, _, rfl, fun F hleaf hcr => ?_⟩
      have hcrk := hcross hk hcr
      obtain ⟨_, hwk⟩ := hwf.read (Value.read_adtField_m298B hk)
      obtain ⟨_, hwf₁⟩ := hwk.read hrK₁
      obtain ⟨-, hvs⟩ := hanc
      have hanc₁ : K₁.AnchorsHidden :=
        Read.anchorsHidden hrK₁ hR.botVml.1 (Values.AnchorsHidden.get hvs k hk)
      have hffR : vs[k].ForgetFreeAlong R :=
        (Value.LoanSpineAlong.foldedSpine R hR).forgetFree_m298B
      exact Value.TrackedCovers_m298B.spine hD (hwfk hk) hR hrK₁ hwR
        (Value.RaiseWrap.trackedCovers_m298B hrw hD hle hleaf hwf₁ hanc₁ (hcrk.lift hrK₁ hffR))
        hcrk.prefix

/-! ### The covers carry across a write of a fold anchor's field -/

/-- **`Env.RevealCarry` across a rewrite of a field of a folded value whose tracked covers come from
    the old field** (round m298B; m295B's `Env.RevealCarry.insertWrap_lsp_m295B` with the field
    obligation `Value.TrackedCovers_m298B` as a hypothesis, asked at the depths whose OUTER frames
    hold the binding only). -/
theorem Env.RevealCarry.fieldCovers_m298B {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q : PathElems} {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} {f' : Value} (hk : k < vs.length)
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hfield : ∀ (d : Nat), Env.outOffset (d + 1) Ω ≤ p → ∀ F, F ⊆ L d →
      Value.TrackedCovers_m298B D Δ (Env.hctx Ξ.thaw Ω) F vs[k] f') :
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
        have hTC := hfield d hge F hF
        exact Env.RevealPayload.envWrite hr' hw' fun _ _ hl hrd hwr =>
          Env.RevealPayload.fieldRewriteMoved_m295B hk hp hl hrd hwr
            fun {T'} {u} => hTC T' u

end Call

/-! ### The covers across a walk write and an ARL-LIFT step -/

/-- The context of the covers weakens the walk's context (`Env.hctx_le_thaw`). -/
theorem Env.hctx_le_thaw_m298B (Γ : BC.LftCtx) (Ω : Env) :
    BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ.thaw Ω) :=
  Env.hctx_le_thaw Γ Ω

/-- **A crossed node of an unburied folded-spine path of an outer binding has no tracked hard
    initial lifetime** (round m298B): on a folded spine only a live reservation has one
    (`Value.FoldedSpineAlong.hardInitLfts_m298B`), and RES-L lands it, i.e. off every folded
    spine, deep below `⊥` or in activated content (`Call.Env.ResLanded_m245I.untracked_m295B`). -/
theorem Env.WalkResL_m298B.crossed {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hres : Env.WalkResL_m298B D L Φ Ω) {i : Nat} {x : String} {root : Value} {R S : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hsp : root.FoldedSpineAlong (R ++ S))
    (hunb : ¬ root.BelowBotD D R ∧ ¬ root.InArlArbContent R) {y : Value} (hy : Read root R y)
    (hS : S ≠ [] ∨ ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (c : Value)
      (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
      y = .resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f τs)
    {d : Nat} (hd : Call.Env.outOffset (d + 1) Ω ≤ i) :
    ∀ a ∈ y.hardInitLfts, a ∉ L d \ Φ d := by
  intro a ha
  have hspR : root.FoldedSpineAlong R := ((Value.FoldedSpineAlong.append_iff_tuD hy).mp hsp).1
  obtain ⟨ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, τs, rfl, hor⟩ :
      ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (c : Value)
        (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
        y = .resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f τs ∧ (a = α₀ ∨ a = β₀) := by
    rcases hS with hS | ⟨ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, τs, rfl⟩
    · exact Value.FoldedSpineAlong.hardInitLfts_m298B hsp hS hy a ha
    · simp only [Value.hardInitLfts, if_true, Finset.mem_insert, Finset.mem_singleton] at ha
      exact ⟨ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, τs, rfl, ha⟩
  exact Call.Env.ResLanded_m245I.untracked_m295B hres.2 hres.1 hget hspR (S := [])
    (by simpa only [List.append_nil] using hunb) hy hd hor

/-- **The covers across a walk write step** (round m298B, items (2) and (3) of
    `reports/bc3-wB-m295.md`): any leaf, any chain. From RES-L (`Env.WalkResL_m298B`) and the
    step's clause `Env.WalkPathUnburied_m298B`, every node the raise crosses, and the de-reserved
    `RL(true)` of a de-reservation leaf, has no tracked hard initial lifetime
    (`Env.WalkResL_m298B.crossed`); the leaf nodes `⊥`, `RL(false)` are forgettability sources,
    the ARL a wrapper; a VML's `ρ` is untracked unless `Env.WalkVmlTracked_m298B`. The field's
    tracked covers then come from the old field (`Call.Value.RaiseWrap.fieldCovers_m298B`,
    context-split through the raised folds of a chain). -/
theorem Env.PostWalkStepW.revealCarry_m298B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hs : Env.PostWalkStepW D Δ Γ Tr Ω Ω') {L Φ : Nat → Finset Lifetime}
    (hres : Env.WalkResL_m298B D L Φ Ω) (hvml : ¬ Env.WalkVmlTracked_m298B D Δ Γ L Φ Ω Ω') :
    Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ Ω Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, hQ, hrK, hrw,
    -, -, -, -, -, hlu, -, hwK, rfl, -⟩ := hs
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hanc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AnchorsHidden :=
    Read.anchorsHidden hrK hQ.var_bot_not_mem.2 (hinv.hiddenWf.2.2.2 _ _ hmem)
  have hspK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong P :=
    Call.Value.RaiseWrap.foldedSpine_m298B hrw
  have hspQP : root.FoldedSpineAlong (Q ++ P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hspK⟩
  have hout : ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → Ω.curFrame.bindings.length ≤ i := by
    intro d hd
    simp only [Call.Env.outOffset] at hd
    omega
  obtain ⟨k, hk, f', τs', hK', hTC⟩ := Call.Value.RaiseWrap.fieldCovers_m298B hrw hD
    (Env.hctx_le_thaw_m298B Γ Ω) hwfK hanc
  obtain ⟨-, -, -, -, -, rfl, -, -, -⟩ := Value.adt.inj hK'
  have hW : Env.hctx Γ.thaw (Ω.update i out) = Env.hctx Γ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  refine Call.Env.RevealCarry.fieldCovers_m298B hk (.base hl hrK) (.base hl hwK rfl) hW
    fun d hd F hF => hTC F ?_ ?_
  · /- the leaf node -/
    intro a ha' haF
    obtain ⟨haL, haΦ⟩ := Finset.mem_sdiff.mp (hF haF)
    cases lf with
    | bot τ_b => simp [Value.WrapLeaf.node, Value.hardInitLfts] at ha'
    | vml ρ τ_N =>
        simp only [Value.WrapLeaf.node, Value.hardInitLfts, Finset.mem_singleton] at ha'
        subst ha'
        exact hvml ⟨i, x, root, out, Q, _, _, P, c, a, τ_N, d, hget, hrK, hrw, hwK, rfl, hd,
          haL, haΦ⟩
    | res ℓ α₀ τ_p v_c vis β₀ β τ_f τs_l =>
        simp only [Value.WrapLeaf.node, Value.hardInitLfts, Bool.false_eq_true, if_false,
          Finset.mem_singleton] at ha'
        subst ha'
        obtain ⟨α, rfl⟩ := Call.Value.RaiseWrap.resLeaf_m298B hrw rfl
        have hy := hrK.append (Call.Value.RaiseWrap.readLeaf_m298B hrw)
        refine Env.WalkResL_m298B.crossed hres hget (S := []) (by simpa using hspQP)
          (hlu (hout d hd) (Q ++ P) [] (by simp) (.inr fun τ h => by cases h)) hy
          (.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩) hd a
          (by simp [Value.hardInitLfts]) (Finset.mem_sdiff.mpr ⟨haL, haΦ⟩)
    | arl α' τ_p' τ_c' β' X => simp [Value.WrapLeaf.node, Value.hardInitLfts] at ha'
  · /- the crossed nodes -/
    intro Q' S y hP hS hy _ a ha' haF
    have hy' := hrK.append hy
    refine Env.WalkResL_m298B.crossed hres hget (S := S)
      (by rw [List.append_assoc, ← hP]; exact hspQP)
      (hlu (hout d hd) (Q ++ Q') S (by rw [List.append_assoc, hP]) (.inl hS)) hy' (.inl hS) hd
      a ha' (hF haF)

/-- **The covers across an ARL-LIFT step** (round m298B): the node `SL(…SL(ARL(N)))` is a wrapper
    over the kept node (`Value.shrWrapArl_wrap_m295B`), written along a loan spine of the field;
    the crossed nodes are untracked by RES-L and the step's clause `Env.WalkPathUnburied_m298B`. -/
theorem Env.PostWalkStepAL_m140D.revealCarry_m298B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hs : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω') {L Φ : Nat → Finset Lifetime}
    (hres : Env.WalkResL_m298B D L Φ Ω) :
    Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ Ω Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, Ls, α', β', τ_p', τ_c',
    X, f', -, hget, hQ, hrK, hwK, hwfK, -, hP, hrN, hwP, -, -, -, -, -, hlu, -, rfl, -⟩ := hs
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hW : Env.hctx Γ.thaw (Ω.update i out) = Env.hctx Γ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  have hout : ∀ d, Call.Env.outOffset (d + 1) Ω ≤ i → Ω.curFrame.bindings.length ≤ i := by
    intro d hd
    simp only [Call.Env.outOffset] at hd
    omega
  have hspP : root.FoldedSpineAlong (Q ++ .field k :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
      ⟨hQ, ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩⟩
  obtain ⟨hE, hEff, hwrap⟩ := Value.shrWrapArl_wrap_m295B α' β' τ_p' τ_c' X N Ls
  refine Call.Env.RevealCarry.fieldCovers_m298B hk (.base hl hrK) (.base hl hwK rfl) hW
    fun d hd F hF => Call.Value.TrackedCovers_m298B.spine hD (hwff.weak hD) hP hrN hwP
      (Call.Value.TrackedCovers_m298B.ofWrap hE hEff hwrap) ?_
  intro P' S y hPS hS hy _ a ha' haF
  have hy' : Read root (Q ++ .field k :: P') y :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hy⟩)
  have hpath : Q ++ .field k :: P = (Q ++ .field k :: P') ++ S := by
    rw [hPS]
    simp
  refine Env.WalkResL_m298B.crossed hres hget (S := S) (by rw [← hpath]; exact hspP)
    (hlu (hout d hd) (Q ++ .field k :: P') S hpath (.inl hS)) hy' (.inl hS) hd a ha' (hF haF)

end BorrowCheck.LLBCA

end
