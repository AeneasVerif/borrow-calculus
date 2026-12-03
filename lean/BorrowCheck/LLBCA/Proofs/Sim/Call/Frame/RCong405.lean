module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.RestoreFresh
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InitProt

/-!
# (R) or a forgettable cover at the new subjects of a call (round m409B; port of m405I's scratch)

`reports/bc3-wI-m405.md` cp. 2, round 4 (RC-port) of its plan; `reports/bc3-wB-m409.md`. The kernel-checked
scratch `Tests/M405IRCongScratch.lean` (w4), ported verbatim:
* `Value.ContainerRCong_m405I` — below a typed container at a visible path of a root, every mutable
  borrow whose initial lifetime satisfies `P` passes (R) in `G` or has a forgettable ancestor-or-self
  strictly below the container (the shape of `Value.ContainerViewKS_m395A`);
* its carry steps `.mono` (weaker context, fewer subjects) and `.write_beside` (a visible write
  beside it), and its use `.cover_of_fail` (the walk's dispatch at a trigger failing (R): a
  forgettable cover — the Dead-Right class at `M`, or forgotten above);
* `Call.CallerRCong_m405I` — the candidate 6th `CallerFacts` conjunct at the NEW subjects of a call
  (initial lifetime hidden and reached from lifetimes no anchor pair of the entry starts at), with
  `.of_le`.
Not yet a conjunct of `CallerFacts` and not read by the dispatch: its producer along the callee body,
the `End {γ}` run and the walk (m405I's round 5, RC-carry) is not done; until then the call-return
End's dead-node case stays in row `candidateT_m206C` (premise `hdn`). Round m443A
(`reports/bc3-wA-m443.md`): the callee half is carried in syntactic form instead (the sixth conjunct
`Call.CallerMbSyn_m443A`; `Call.callPtr_newSubjOffSpine_m443A`): at the `End {γ}` entry no subject
is at a pinnable position, so at pinnable positions this fact holds vacuously there; the "(R) or
cover" content is the End run's landing cover.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m409B; candidate of m405I): below a typed container `y` at a visible path of `root`, every mutable borrow
    with a view whose initial lifetime satisfies `P` passes (R) in `G`, or has a forgettable
    ancestor-or-self strictly below `y`. -/
def Value.ContainerRCong_m405I (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx)
    (P : Lifetime → Prop) (root : Value) : Prop :=
  ∀ (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c : Value) (ℓ : LoanId) (α₀ a : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → P α₀ →
    HasType D Δ G ∅ w τ_p ∨
      ∃ R₁ R₂ d, R = R₁ ++ R₂ ∧ Read c R₁ d ∧
        ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside d.toBC

/-- Carry step 1: a weaker context and fewer subjects keep the fact. -/
theorem Value.ContainerRCong_m405I.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {G G' : BC.LftCtx}
    {P P' : Lifetime → Prop} {root : Value} (h : root.ContainerRCong_m405I D Δ G P)
    (hP : ∀ α₀, P' α₀ → P α₀) (hle : BC.Ctx.Le G G') :
    root.ContainerRCong_m405I D Δ G' P' := by
  intro Q₀ e R y c ℓ α₀ a τ_p_0 τ_p w hv hy hct hyc hr hP'
  rcases h Q₀ e R y c ℓ α₀ a τ_p_0 τ_p w hv hy hct hyc hr (hP α₀ hP') with ht | ⟨R₁, R₂, d, hR, hd, Α, ins, hf⟩
  · exact .inl (HasType.mono hle ht)
  · exact .inr ⟨R₁, R₂, d, hR, hd, Α, ins, BC.Forgettable.mono hle hf⟩

/-- Carry step 2 (twin of `Value.ContainerViewKS_m395A.write_beside`): a write at a visible path
    `Pw` of `u_c` keeps the fact at every subject off `Pw`. -/
theorem Value.ContainerRCong_m405I.write_beside {D : BC.DeclCtx} {Δ : TyVarCtx}
    {G : BC.LftCtx} {P : Lifetime → Prop} {u_c v u' : Value} {Pw : PathElems}
    (h : u_c.ContainerRCong_m405I D Δ G P) (hvisP : u_c.VisibleAlong Pw)
    (hw : Write u_c Pw v u') {Q₀ R : PathElems} {e : PathElem} {y d : Value}
    (hQ : u'.VisibleAlong Q₀) (hy : Read u' Q₀ y) (hct : y.IsContentContainer)
    (hyd : y.childAt e = some d) (hn : ¬ Pw <+: Q₀ ++ e :: R) :
    ∀ ℓ α₀ a τ_p_0 τ_p w, Read d R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → P α₀ →
      HasType D Δ G ∅ w τ_p ∨
        ∃ R₁ R₂ d', R = R₁ ++ R₂ ∧ Read d R₁ d' ∧
          ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside d'.toBC := by
  have hQ₀ : u_c.VisibleAlong Q₀ := (hw.visibleAlong_iff Q₀ fun e' S hS =>
    hn ⟨e' :: S ++ e :: R, by rw [hS]; simp⟩).mp hQ
  obtain ⟨y₀, hy₀, hct₀, hyd₀⟩ : ∃ y₀, Read u_c Q₀ y₀ ∧ y₀.IsContentContainer ∧
      y₀.childAt e = some d := by
    rcases hw.read_cases hy with ⟨-, hs⟩ | ⟨S, hS, -⟩ | ⟨S, hPS, hne, old, hold, hwo⟩
    · exact ⟨y, hs, hct, hyd⟩
    · exact absurd ⟨S ++ e :: R, by rw [hS]; simp⟩ hn
    · obtain ⟨e', S', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hold_ct : old.IsContentContainer := (hwo.isContentContainer_cons).mp hct
      by_cases hee : e' = e
      · subst hee
        obtain ⟨c, hc⟩ := Value.VisibleAlong.visibleChildAt_of_read' (hPS ▸ hvisP) hold
        rw [hold_ct.visibleChildAt] at hc
        cases hc
      · have hdis : PathElems.Disjoint (e' :: S') [e] := by
          refine ⟨fun ⟨t, ht⟩ => hee ?_, fun ⟨t, ht⟩ => hee ?_⟩
          · simp only [List.cons_append, List.cons.injEq] at ht
            exact ht.1
          · simp only [List.cons_append, List.cons.injEq] at ht
            exact ht.1.symm
        have hr := (hwo.read_disjoint_value hdis).mp (Read.cons_iff.mpr ⟨d, hyd, .base rfl rfl⟩)
        obtain ⟨d', hd', hdr⟩ := Read.cons_iff.mp hr
        obtain rfl : d' = d := Read.det (.base rfl rfl) hdr
        exact ⟨old, hold, hold_ct, hd'⟩
  exact fun ℓ α₀ a τ_p_0 τ_p w hr hP => h Q₀ e R y₀ d ℓ α₀ a τ_p_0 τ_p w hQ₀ hy₀ hct₀ hyd₀ hr hP

/-- The dispatch's use: at a subject failing (R) (the row's `hnt`), the fact gives a forgettable
    ancestor-or-self below the container — `M` itself (its view forgettable: the Dead-Right class,
    DG-4) or a node strictly above it (forgotten above: FORG-INV, m390I). -/
theorem Value.ContainerRCong_m405I.cover_of_fail {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {P : Lifetime → Prop} {root : Value} (h : root.ContainerRCong_m405I D Δ G P)
    {Q₀ : PathElems} {e : PathElem} {R : PathElems} {y c : Value} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : root.VisibleAlong Q₀) (hy : Read root Q₀ y) (hct : y.IsContentContainer)
    (hyc : y.childAt e = some c) (hr : Read c R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hP : P α₀) (hnt : ¬ HasType D Δ G ∅ w τ_p) :
    ∃ R₁ R₂ d, R = R₁ ++ R₂ ∧ Read c R₁ d ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside d.toBC :=
  (h Q₀ e R y c ℓ α₀ a τ_p_0 τ_p w hv hy hct hyc hr hP).resolve_left hnt

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- Proof-only (round m409B; candidate 6th conjunct of `CallerFacts`, m405I): at a named binding `u` of the caller's frame
    after a call made in `Γ` from `Ω`, for every set `F` of the caller's live, non-frozen lifetimes
    from which no anchor pair of `Ω` starts, the NEW subjects (initial lifetime hidden and reached
    from `F`) below typed containers at visible paths pass (R) in the caller's context after the call,
    or have a forgettable cover. -/
def CallerRCong_m405I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) (u : Value) :
    Prop :=
  ∀ F : Finset Lifetime, F ⊆ Γ.live → Disjoint F Γ.frozen → (∀ p ∈ Ω.anchors, p.1 ∉ F) →
    u.ContainerRCong_m405I D Δ (Env.hctx Γ Ω') (fun α₀ => α₀ ∈ Ω'.reach F ∧ α₀ ∈ Ω'.hidden)

/-- The conjunct is monotone in the post-call state's reach / hidden sets and context. -/
theorem CallerRCong_m405I.of_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' Ω'' : Env} {u : Value} (h : CallerRCong_m405I D Δ Γ Ω Ω' u)
    (hreach : ∀ F a, a ∈ Ω''.reach F → a ∈ Ω''.hidden → a ∈ Ω'.reach F ∧ a ∈ Ω'.hidden)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω') (Env.hctx Γ Ω'')) : CallerRCong_m405I D Δ Γ Ω Ω'' u :=
  fun F hF hd ha => (h F hF hd ha).mono (fun a ha' => hreach F a ha'.1 ha'.2) hle

end BorrowCheck.LLBCA.Call

end
