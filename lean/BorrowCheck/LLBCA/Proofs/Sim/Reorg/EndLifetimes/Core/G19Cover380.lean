module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TckScoped371

/-!
# CE: a carried cover below a named root (round m380A, T5a of `reports/bc3-wI-m377.md`)

A **cover** of a state `Ω` at `(pos, Q)` (`Env.CoverAt_m380A`) is a node `⟨pos, Q⟩` whose BC view has
an endable source (`BCValueEndableSource`), every node strictly above it on its path being a cover
node (`Value.CoverNode_m380A`: a structural node, a fake mutable or shared loan, or a mutable borrow
or reserved loan with a live initial lifetime). At the CallPtr `End {γ}` the written output `v_out`
at the destination `π_dest` is one (its source is the visible output type `τ_out`, hidden-free; the
nodes above it are visible caller nodes with live hard heads, `hvisLive` of
`callPtr_frozen_induction_step`).

* `Env.CoverAt_m380A.write` / `.step` / `.checked` / `.shrEnvEnd`: the cover is carried along the
  End phase — a write below the cover lowers it (`Write.subtype_back_le`), a write beside it keeps it,
  a write strictly above it is a view reset of a cover node that keeps the children
  (`DirectReorgEnd.writes_m380A`).
* `Env.killStep_of_coverEvidenceScoped_m377I` (m377I's scratch, ported): W read from a cover node.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Cover nodes and writes -/

/-- A write strictly below a cover node keeps it a cover node (the head is kept). -/
theorem Value.CoverNode_m380A.write_cons {Ξ : BC.LftCtx} {n n' new : Value} {e : PathElem}
    {T : PathElems} (hw : Write n (e :: T) new n') (h : n.CoverNode_m380A Ξ) :
    n'.CoverNode_m380A Ξ := by
  cases hw with
  | base hp _ => cases hp
  | var hv _ ho _ | derefBox hv _ ho _ | derefMutBorrow hv _ ho _ | cyclicMutBorrow hv _ ho _
  | pinnedMutBorrow hv _ ho _ | virtualMutLoan hv _ ho _ | fakeMutLoan hv _ ho _ | bot hv _ ho _
  | deadMutBorrow hv _ ho _ | deadShrBorrow hv _ ho _ | shrLoan hv _ ho _
  | activatedResBorrow hv _ ho _ | resLoan hv _ ho _ | activatedResLoan hv _ ho _
  | cyclicResLoan hv _ ho _ | ifThenElse hv _ ho _ =>
      subst hv ho
      exact h
  | fieldTuple hv _ _ ho _ =>
      subst hv ho
      trivial
  | fieldAdt hv _ _ ho _ =>
      subst hv ho
      trivial
  | fieldVariants hv _ _ ho _ =>
      subst hv ho
      trivial

/-- **A visible node with a live hard head is a cover node** (the nodes above the destination of
    `Eval-CallPtr-Body-Return`: visible, with their hard heads live, `hvisLive`). -/
theorem Value.coverNode_of_visible_m380A {Ξ : BC.LftCtx} {n c : Value} {e : PathElem}
    (hv : n.visibleChildAt e = some c) (hh : n.HardHeadLive Ξ) : n.CoverNode_m380A Ξ := by
  cases n with
  | tuple | box | adt | variants | ifThenElse | fakeMutLoan | shrLoan => trivial
  | mutBorrow => exact hh
  | resLoan res =>
      cases res with
      | true => exact hh.1 rfl
      | false => simp [Value.visibleChildAt] at hv
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | shrBorrow | deadMutBorrow | deadShrBorrow | resBorrow | activatedResLoan | activatedResBorrow
  | cyclicResLoan | cyclicResBorrow | bot | fnPtr =>
      simp [Value.visibleChildAt] at hv

/-- Erasing the cyclic sets keeps a cover node. -/
theorem Value.coverNode_eraseCyclicSets_m380A {Ξ : BC.LftCtx} (v : Value) :
    v.eraseCyclicSets.CoverNode_m380A Ξ ↔ v.CoverNode_m380A Ξ := by
  cases v with
  | lit | var | tuple | mutBorrow | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | resLoan | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | variants | fnPtr
  | ifThenElse =>
      simp only [Value.eraseCyclicSets, Value.CoverNode_m380A]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp only [Value.eraseCyclicSets, Value.CoverNode_m380A]
      | some _ => simp only [Value.eraseCyclicSets, Value.CoverNode_m380A]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp only [Value.eraseCyclicSets, Value.CoverNode_m380A]
      | some _ => simp only [Value.eraseCyclicSets, Value.CoverNode_m380A]
  | bot o _ =>
      cases o with
      | none => simp only [Value.eraseCyclicSets, Value.CoverNode_m380A]
      | some _ => simp only [Value.eraseCyclicSets, Value.CoverNode_m380A]

/-- A read that is not strictly below a write's path, carried forward: unchanged, or the write
    lies at or below it. -/
theorem Write.read_fwd_m380A {root root' new x : Value} {P R : PathElems}
    (hw : Write root P new root') (hR : Read root R x) (hn : ¬ ∃ e T, R = P ++ e :: T) :
    ∃ x', Read root' R x' ∧ (x' = x ∨ ∃ T, P = R ++ T ∧ Write x T new x') := by
  by_cases hRP : R <+: P
  · obtain ⟨T, rfl⟩ := hRP
    obtain ⟨v₁, v₁', h₁, hw₁, hw₀⟩ := Write.split hw
    obtain rfl := Read.det h₁ hR
    exact ⟨v₁', hw₀.readback, .inr ⟨T, rfl, hw₁⟩⟩
  · have hPR : ¬ P <+: R := by
      rintro ⟨T, rfl⟩
      cases T with
      | nil => exact hRP (by rw [List.append_nil])
      | cons e T => exact hn ⟨e, T, rfl⟩
    exact ⟨x, (hw.read_disjoint_value ⟨hPR, hRP⟩).mpr hR, .inl rfl⟩

/-- A node with the same children reads the same values below it. -/
theorem Read.of_sameChildren_m380A {n n' x : Value} {e : PathElem} {T : PathElems}
    (hc : ∀ e, n'.childAt e = n.childAt e) (h : Read n (e :: T) x) : Read n' (e :: T) x := by
  obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp h
  exact Read.cons_iff.mpr ⟨d, (hc e).trans hd, hdT⟩

/-- The path part of a cover inside a root: every strict prefix of `Q` reads a cover node. -/
def Value.CoverPath_m380A (Ξ : BC.LftCtx) (root : Value) (Q : PathElems) : Prop :=
  ∀ Q₁ e Q₂, Q = Q₁ ++ e :: Q₂ → ∃ n, Read root Q₁ n ∧ n.CoverNode_m380A Ξ

/-- **A lowering write that keeps cover nodes keeps a cover**: the path stays made of cover nodes
    and the node at `Q` is lowered (a write at or below it) or kept (beside it, or strictly above
    it: a view reset of a cover node, which keeps the children). -/
theorem Value.coverWrite_m380A {Δ : TyVarCtx} {Γk Ξ : BC.LftCtx} {root root' old new c : Value}
    {P Q : PathElems} (hw : Write root P new root') (hr : Read root P old)
    (hlk : Value.LowKeep_m380A D Δ Γk Ξ old new)
    (hpath : Value.CoverPath_m380A Ξ root Q) (hc : Read root Q c) (hvw : root.VariantsWf D Δ.toBC) :
    Value.CoverPath_m380A Ξ root' Q ∧
      ∃ c', Read root' Q c' ∧ ∀ Α, BC.Subtype D Δ.toBC Γk Α c'.toBC c.toBC := by
  by_cases hs : ∃ e T, Q = P ++ e :: T
  · obtain ⟨e, T, rfl⟩ := hs
    obtain ⟨n, hn, hcn⟩ := hpath P e T rfl
    obtain rfl := Read.det hn hr
    obtain ⟨hcn', hch, -⟩ := hlk.2 hcn
    have hbelow : ∀ {e' : PathElem} {T' : PathElems} {x : Value}, Read root (P ++ e' :: T') x →
        Read root' (P ++ e' :: T') x := by
      intro e' T' x hx
      obtain ⟨m, hm, hmx⟩ := Read.split hx
      obtain rfl := Read.det hm hr
      exact hw.readback.append (Read.of_sameChildren_m380A hch hmx)
    refine ⟨fun Q₁ e' Q₂ hQ => ?_, c, hbelow hc, fun _ => .reflOld rfl⟩
    have hQ₁ : Q₁ <+: P ++ e :: T := ⟨e' :: Q₂, hQ.symm⟩
    rcases List.prefix_or_prefix_of_prefix hQ₁ (List.prefix_append P (e :: T)) with h₁ | h₁
    · obtain ⟨S, hS⟩ := h₁
      cases S with
      | nil =>
          rw [List.append_nil] at hS
          subst hS
          exact ⟨new, hw.readback, hcn'⟩
      | cons e'' S =>
          subst hS
          obtain ⟨n₁, n₁', h₁, hw₁, hw₀⟩ := Write.split hw
          obtain ⟨n, hn, hcn₁⟩ := hpath Q₁ e'' (S ++ e :: T) (by simp)
          obtain rfl := Read.det hn h₁
          exact ⟨n₁', hw₀.readback, hcn₁.write_cons hw₁⟩
    · obtain ⟨S, rfl⟩ := h₁
      cases S with
      | nil =>
          rw [List.append_nil]
          exact ⟨new, hw.readback, hcn'⟩
      | cons e'' S =>
          obtain ⟨n, hn, hcn₁⟩ := hpath (P ++ e'' :: S) e' Q₂ hQ
          exact ⟨n, hbelow hn, hcn₁⟩
  · refine ⟨fun Q₁ e' Q₂ hQ => ?_, ?_⟩
    · obtain ⟨n, hn, hcn⟩ := hpath Q₁ e' Q₂ hQ
      have hn' : ¬ ∃ e T, Q₁ = P ++ e :: T := by
        rintro ⟨e, T, rfl⟩
        exact hs ⟨e, T ++ e' :: Q₂, by rw [hQ]; simp⟩
      obtain ⟨n', hrn', h | ⟨T, hT, hwT⟩⟩ := Write.read_fwd_m380A hw hn hn'
      · exact ⟨n', hrn', h ▸ hcn⟩
      · cases T with
        | nil => exact absurd ⟨e', Q₂, by rw [hQ, hT, List.append_nil]⟩ hs
        | cons e'' T => exact ⟨n', hrn', hcn.write_cons hwT⟩
    · obtain ⟨c', hc', h | ⟨T, hT, hwT⟩⟩ := Write.read_fwd_m380A hw hc hs
      · subst h
        exact ⟨c', hc', fun _ => .reflOld rfl⟩
      · subst hT
        obtain ⟨m, hm, hmold⟩ := Read.split hr
        obtain rfl := Read.det hm hc
        exact ⟨c', hc', hwT.subtype_back_le hmold hlk.1 (hvw.read hc)⟩

/-! ### The carried cover -/

/-- **A cover of `Ω` at `(pos, Q)`** (round m380A, CE): every node strictly above `⟨pos, Q⟩` is a
    cover node in `Ξ`, and the node at `⟨pos, Q⟩` has an endable source (in `Γs`, valid in `Γv`).
    At the CallPtr `End {γ}`: the destination `π_dest`, the source `τ_out` valid in the caller's
    (hidden-free) context. -/
def Env.CoverAt_m380A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γs Γv : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ξ : BC.LftCtx) (pos : Nat) (Q : PathElems) (Ω : Env) : Prop :=
  (∀ Q₁ e Q₂, Q = Q₁ ++ e :: Q₂ → ∃ n, EnvRead Ω ⟨pos, Q₁⟩ n ∧ n.CoverNode_m380A Ξ) ∧
    ∃ c, EnvRead Ω ⟨pos, Q⟩ c ∧ BCValueEndableSource D Δ Γs Γv Alpha c.toBC

/-- An environment read at a position, through the root there. -/
theorem EnvRead.root_iff_m380A {Ω : Env} {pos : Nat} {v : Value} (hl : Ω.lookup pos = some v)
    {R : PathElems} {x : Value} : EnvRead Ω ⟨pos, R⟩ x ↔ Read v R x := by
  constructor
  · intro h
    cases h with
    | base hl' hrd =>
        change Ω.lookup pos = _ at hl'
        rw [hl] at hl'
        cases hl'
        exact hrd
  · exact fun h => .base hl h

section
variable {Δ : TyVarCtx} {Γs Γv Ξ : BC.LftCtx} {Alpha : Finset Lifetime} {pos : Nat}
  {Q : PathElems}

/-- **A lowering write keeping cover nodes keeps a cover.** -/
theorem Env.CoverAt_m380A.write {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Env.CoverAt_m380A D Δ Γs Γv Alpha Ξ pos Q Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hlk : Value.LowKeep_m380A D Δ (Γs.kill Alpha) Ξ old new)
    (hvw : Env.VariantsWf D Δ Ω) :
    Env.CoverAt_m380A D Δ Γs Γv Alpha Ξ pos Q Ω' := by
  obtain ⟨hpath, c, hc, hsrc⟩ := h
  by_cases hpos : π.pos = pos
  · cases hw with
    | @base v v' hl hwr hΩ =>
        rw [hpos] at hl
        have hl' : Ω'.lookup pos = some v' := by
          rw [hΩ, hpos]
          exact Env.lookup_update_self hl
        have hrd : Read v π.projs old := by
          have hr' : EnvRead Ω ⟨pos, π.projs⟩ old := by rw [← hpos]; exact hr
          exact (EnvRead.root_iff_m380A hl).mp hr'
        obtain ⟨hp', c', hc', hsub⟩ := Value.coverWrite_m380A hwr hrd hlk
          (fun Q₁ e Q₂ hQ => by
            obtain ⟨n, hn, hcn⟩ := hpath Q₁ e Q₂ hQ
            exact ⟨n, (EnvRead.root_iff_m380A hl).mp hn, hcn⟩)
          ((EnvRead.root_iff_m380A hl).mp hc) (hvw.root hl)
        refine ⟨fun Q₁ e Q₂ hQ => ?_, c', (EnvRead.root_iff_m380A hl').mpr hc',
          BCValueEndableSource_mono (hsub ∅) hsrc⟩
        obtain ⟨n, hn, hcn⟩ := hp' Q₁ e Q₂ hQ
        exact ⟨n, (EnvRead.root_iff_m380A hl').mpr hn, hcn⟩
  · have hd : ∀ R, Path.Disjoint π ⟨pos, R⟩ := fun R => Path.disjoint_of_pos_ne hpos
    refine ⟨fun Q₁ e Q₂ hQ => ?_, c, (hw.read_disjoint (hd Q)).mpr hc, hsrc⟩
    obtain ⟨n, hn, hcn⟩ := hpath Q₁ e Q₂ hQ
    exact ⟨n, (hw.read_disjoint (hd Q₁)).mpr hn, hcn⟩

/-- Enlarging the sets stored in cyclic values keeps a cover. -/
theorem Env.CoverAt_m380A.of_cyclicSetsEq {Ω Ω' : Env}
    (h : Env.CoverAt_m380A D Δ Γs Γv Alpha Ξ pos Q Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.CoverAt_m380A D Δ Γs Γv Alpha Ξ pos Q Ω' := by
  obtain ⟨hpath, c, hc, hsrc⟩ := h
  refine ⟨fun Q₁ e Q₂ hQ => ?_, ?_⟩
  · obtain ⟨n, hn, hcn⟩ := hpath Q₁ e Q₂ hQ
    obtain ⟨n', hn', he⟩ := hn.cyclicSetsEq heq
    refine ⟨n', hn', ?_⟩
    rw [← Value.coverNode_eraseCyclicSets_m380A, ← he, Value.coverNode_eraseCyclicSets_m380A]
    exact hcn
  · obtain ⟨c', hc', he⟩ := hc.cyclicSetsEq heq
    refine ⟨c', hc', ?_⟩
    rwa [← Value.toBC_eraseCyclicSets c', ← he, Value.toBC_eraseCyclicSets]

/-- **A cover across one `DirectReorgEnd` step** of the phase context `Ξ = kill(Γs, Α)`. -/
theorem Env.CoverAt_m380A.step {s t : Env} (hK : Γs.kill Alpha = Ξ)
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞs : Env.hctx Ξ s = Ξ)
    (h : Env.CoverAt_m380A D Δ Γs Γv Alpha Ξ pos Q s) (hstep : DirectReorgEnd D Δ Ξ s t) :
    Env.CoverAt_m380A D Δ Γs Γv Alpha Ξ pos Q t := by
  rcases DirectReorgEnd.writes_m380A (Γ := Γs) hK hwf hΞs hstep with
    heq | ⟨π, o, n, hr, hw, hlk⟩ |
      ⟨π₁, o₁, n₁, s₁, π₂, o₂, n₂, hr₁, hw₁, hvn₁, hlk₁, hr₂, hw₂, hlk₂⟩
  · exact h.of_cyclicSetsEq heq
  · exact h.write hr hw hlk hwf.variantsWf
  · exact (h.write hr₁ hw₁ hlk₁ hwf.variantsWf).write hr₂ hw₂ hlk₂
      (hw₁.variantsWf hwf.variantsWf hvn₁)

/-- **A cover along a checked trace** of the phase context `Ξ = kill(Γs, Α)`. -/
theorem Env.CoverAt_m380A.checked {Ω Ω' : Env} (hK : Γs.kill Alpha = Ξ)
    (hs : ReorgEnd.Checked D Δ Ξ Ω Ω') (h : Env.CoverAt_m380A D Δ Γs Γv Alpha Ξ pos Q Ω) :
    Env.CoverAt_m380A D Δ Γs Γv Alpha Ξ pos Q Ω' := by
  induction hs with
  | refl => exact h
  | @tail b c _ hlast ih =>
      obtain ⟨hwf, -, hstep, Γ₀, A₀, Ω_r, heq, -⟩ := hlast
      have hΞs : Env.hctx Ξ b = Ξ := by
        rw [heq]
        exact Env.hctx_idem _ _
      exact ih.step hK hwf hΞs hstep

/-- **A cover across the batch of hard shared borrows** (`ShrEnvEnd`): each step writes a dead
    shared borrow over a shared borrow (no cover node), lowering its view. -/
theorem Env.CoverAt_m380A.shrEnvEnd {Ω Ω' : Env} (hK : Γs.kill Alpha = Ξ)
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) → BC.LftLe Ξ α (some α₀))
    (hs : ShrEnvEnd Ξ Ω Ω') (h : Env.CoverAt_m380A D Δ Γs Γv Alpha Ξ pos Q Ω)
    (hvw : Env.VariantsWf D Δ Ω) :
    Env.CoverAt_m380A D Δ Γs Γv Alpha Ξ pos Q Ω' := by
  induction hs with
  | refl => exact h
  | @tail b c hprefix hlast ih =>
      cases hlast with
      | kill hr hd hw =>
          refine ih.write hr hw ⟨fun _ => ?_, fun h => h.elim⟩ (ShrEnvEnd.variantsWf hprefix hvw)
          subst hK
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl
            (.deadLe (hd.leDead (hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr))))
            (.reflOld rfl)

end

/-! ### W read from a cover node (m377I's scratch, ported) -/

/-- **W read from a cover node** (the twin of `Env.killStep_of_rootEvidenceScoped_m371A` whose
    evidence starts at the node `⟨pos, Q⟩` instead of the root): a mutable borrow below a node whose
    BC view has an endable source valid in `Γs` has its kill-step at its view, or a live witness
    `b' ≤ α` live in `Γs` or hidden by a fold at a strict prefix of its own path. -/
theorem Env.killStep_of_coverEvidenceScoped_m377I {Δ : TyVarCtx} {Γ Γs Ξ : BC.LftCtx}
    {Alpha : Finset Lifetime} {u : Env}
    (hK : Γ.kill Alpha = Ξ) (hwfK : Env.WellFormed D Δ Ξ u true) (hcl : Env.hctx Ξ u = Ξ)
    (hAD : ∀ p ∈ u.bindings, p.2.AnchorsDead Ξ)
    {pos : Nat} {Q : PathElems} {c : Value} (henv : EnvRead u ⟨pos, Q⟩ c)
    (hsrc : BCValueEndableSource D Δ Γ Γs Alpha c.toBC)
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnf : α₀ ∉ Ξ.frozen) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p ∨
      ∃ b' : Option Lifetime, ¬ BC.LftDead Ξ b' ∧ BC.LftGe Ξ α b' ∧
        ∀ z, b' = some z → BC.LftLive Γs z ∨ u.InsideFoldedHiding ⟨pos, Q ++ P⟩ z := by
  subst hK
  have hD := hwfK.declsWf
  have hwfb : ∀ p ∈ u.bindings, p.2.WellFormed D Δ (Γ.kill Alpha) ∅ true := by
    have h := hwfK.bindingsWf
    rwa [hcl] at h
  have henvT : EnvRead u ⟨pos, Q ++ P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := henv.append hr
  have hw := Env.wellFormed_read_at hwfb henvT hD
  have hwc := Env.wellFormed_read_at hwfb henv hD
  have hclK : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) u) (Γ.kill Alpha) := by
    rw [hcl]; exact BC.Ctx.Le.refl _
  have hmode := Env.readMode hwfK hclK (by rw [hcl]) (fun b v hm => hAD (b, v) hm)
  obtain ⟨Γe', hsc, hev⟩ := Value.EvS_m371A.readOf hwfK (BC.Ctx.Le.refl _) (subset_refl _) hclK
    hmode (fun η hη => hcl ▸ Env.hidden_not_dead_hctx η hη) henv hwc
    (.inr (.inl hsrc)) hr
  rcases hev with ⟨Αf, inside, Γf, hle', hf⟩ | hs | ⟨Γw, Α, hfr, -, hfz⟩
  · cases hf with
    | mutBorrow htarget hsub _ =>
        injection htarget
        subst_vars
        exact .inl (hsub.mono (hle'.kill _))
    | _ => simp only [reduceCtorEq] at *
  · rcases BCValueEndableSource.killStep_or_live_valid_m371A hD
        (by simpa only [Value.toBC] using (hw.weak hD).toBCWF)
        (by simpa only [Value.toBC] using (hw.weak hD).toBC_closed)
        (by simpa only [Value.toBC] using hs) with hk | ⟨b', hnd, hge, hlv⟩
    · exact .inl hk
    · refine .inr ⟨b', hnd, hge, fun z hz => ?_⟩
      rcases hsc z (hlv z hz) with h | h
      · exact .inl h
      · exact .inr (by simpa using h)
  · exact absurd (hfr hfz.1) hnf

end BorrowCheck.LLBCA

end
