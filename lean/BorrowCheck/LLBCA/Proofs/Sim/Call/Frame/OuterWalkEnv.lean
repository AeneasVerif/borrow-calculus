module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport

/-!
# `outer_revealed_covered` across an outer-frame walk

The environment-level walk lemma of `reports/bc3-hcs-design-v16.md` §6.7, in the form corrected
by the G3 follow-up (`reports/bc3-g3-refute.md`, w1 Round 26). The walk rewrites the **content**
`c` of a typed container `K` (the P7d′ container) into `c'`. Three facts make covers survive:
- `K` keeps its BC view, which reads only its header and stored types (`Write.toBC_through`), so
  covers at or above `K` keep their BC view;
- a typed container has no visible child, so no obligation's container lies below `K`;
- inside `c`, `Value.WalkTree.classify` / `Value.WalkTree.cover` move the covers, given P37 (b)
  (`hP37b`, a hypothesis: P37 is paper, stage 8).

A walk step that creates a container is therefore harmless here: it would lie below `K`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A typed container has no visible child. -/
theorem Value.IsContentContainer.visibleChildAt_none {y : Value} (h : y.IsContentContainer)
    (e : PathElem) : y.visibleChildAt e = none := by
  cases y with
  | adt T n cons =>
      cases cons with | false | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.IsContentContainer, Value.visibleChildAt]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | variants | bot | fnPtr | ifThenElse => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.IsContentContainer, Value.visibleChildAt]

/-- The BC view of a folded value does not read its fields. -/
theorem Value.toBC_fold_content {T : String} {n : Nat} (a : Option AdtHeader)
    {τs : List BC.Ty} (vs vs' : List Value) {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} :
    (Value.adt T n false a τs vs' ηs ζ φ).toBC = (Value.adt T n false a τs vs ηs ζ φ).toBC := by
  cases a with
  | none => simp [Value.toBC]
  | some p =>
      obtain ⟨αs, θ₀⟩ := p
      simp [Value.toBC]

/-- The BC view of a typed container does not read its content. -/
theorem Write.toBC_container {K c' K' : Value} {e : PathElem} (hct : K.IsContentContainer)
    (hw : Write K [e] c' K') : K'.toBC = K.toBC := by
  cases hw with
  | base hP _ => cases hP
  | @fieldAdt _ _ _ _ _ _ _ cons =>
      subst_vars
      cases cons
      · exact Value.toBC_fold_content _ _ _
      · simp [Value.IsContentContainer] at hct
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | bot | shrLoan | activatedResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | fieldTuple | fieldVariants | ifThenElse | deadMutBorrow | deadShrBorrow =>
      subst_vars; simp_all [Value.toBC, Value.IsContentContainer]

/-- **A write in the content of a typed container keeps the BC view of every node at or above
    the container.** -/
theorem Write.toBC_through {w w' K c' : Value} {T : PathElems} {e : PathElem}
    (hw : Write w (T ++ [e]) c' w') (hK : Read w T K) (hct : K.IsContentContainer) :
    w'.toBC = w.toBC := by
  obtain ⟨K₀, K', hK₀, hwK, hwo⟩ := Write.split hw
  obtain rfl := Read.det hK₀ hK
  exact Write.toBC_congr hwo hK (Write.toBC_container hct hwK)

/-- Proof-only: `outer_revealed_covered` inside one root value, for the obligated hard initial
    lifetimes `P` and the forgettability context `Ξ` (ORC: neither frozen nor hidden; the
    `RevealCarry` payload: tracked). -/
def Value.OrcCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (P : Lifetime → Prop)
    (r : Value) : Prop :=
  ∀ (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c u : Value),
    r.VisibleAlong Q₀ → Read r Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R u → r.ForgetFreeAlong (Q₀ ++ e :: R) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (∃ a ∈ u.hardInitLfts, P a) →
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC

/-- The pre-state container and content of an obligation, read back through a write that does
    not reach below the container's position. -/
private theorem Value.orc_pre_parts {root u : Value} {Q₀ R : PathElems} {e₀ : PathElem}
    {y : Value} (hy : Read root Q₀ y) (hu : Read root (Q₀ ++ e₀ :: R) u) :
    ∃ c₀, y.childAt e₀ = some c₀ ∧ Read c₀ R u := by
  have hu' : Read root (Q₀ ++ (e₀ :: R)) u := hu
  obtain ⟨m, hm, hr⟩ := hu'.split
  obtain rfl := Read.det hm hy
  obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
  exact ⟨c₀, hc₀, hr'⟩

/-- **The walk lemma at the value level** (`reports/bc3-hcs-design-v16.md` §6.7, corrected:
    `reports/bc3-g3-refute.md`, w1 Round 26): writing the walked content `c'` of a typed
    container `K` keeps `outer_revealed_covered` inside the root, given P37 (b) (`hP37b`). -/
theorem Value.OrcCovered.walk {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {P : Lifetime → Prop} {root root' K c c' : Value} {Q : PathElems}
    {e : PathElem} {Αr : BC.LftSet} {ad : Bool} (hD : D.WellFormed)
    (h : root.OrcCovered D Δ Ξ P) (hwf : root.WellFormed D Δ Ξ Αr ad)
    (hah : root.AnchorsHidden) (hFz : ∀ a, P a → a ∉ Ξ.frozen)
    (hK : Read root Q K) (hctK : K.IsContentContainer) (hKc : K.childAt e = some c)
    (hw : Write root (Q ++ [e]) c' root') (t : Value.WalkTree c c')
    (hP37b : ∀ Pc x, t.Crossed Pc → Read c Pc x → c.ForgetFreeAlong Pc →
      ∀ a ∈ x.hardInitLfts, ¬ P a) :
    root'.OrcCovered D Δ Ξ P := by
  intro Q₀ e₀ R y' c₀' u' hvis hy' hct' hyc' hu' hfree hmb ⟨a, ha, haP⟩
  obtain ⟨K₀, K', hK₀, hwK, hwo⟩ := Write.split hw
  obtain rfl : K = K₀ := Read.det hK hK₀
  have hK' : Read root' Q K' := hwo.readback
  have hctK' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hctK
  have hrc : Read root (Q ++ [e]) c := hK.append (Read.cons_iff.mpr ⟨c, hKc, .base rfl rfl⟩)
  have hrc' : Read root' (Q ++ [e]) c' := hw.readback
  -- no obligation's container lies below `K`, which has no visible child
  have hF1 : ∀ S, Q₀ ≠ (Q ++ [e]) ++ S := by
    intro S hQ
    rw [hQ, List.append_assoc, List.singleton_append] at hvis
    have hvQ := Value.visibleAlong_append_read hvis hK'
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hvQ
    rw [hctK'.visibleChildAt_none] at hd
    cases hd
  have hu'' : Read root' (Q₀ ++ e₀ :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c₀', hyc', hu'⟩)
  obtain ⟨y, hy, hct⟩ : ∃ y, Read root Q₀ y ∧ y.IsContentContainer := by
    rcases Write.read_cases hw hy' with ⟨-, h'⟩ | ⟨S, hS, -⟩ | ⟨S, -, hSne, old, hold, hwold⟩
    · exact ⟨y', h', hct'⟩
    · exact absurd hS (hF1 S)
    · cases S with
      | nil => exact absurd rfl hSne
      | cons s S => exact ⟨old, hold, (hwold.isContentContainer_cons).mp hct'⟩
  have hvis₀ : root.VisibleAlong Q₀ :=
    (Write.visibleAlong_iff hw Q₀ fun e' S h' => hF1 (e' :: S) h').mp hvis
  have hnf : ¬ u'.Frozen Ξ := fun hfz => by
    exact hFz a haP (Value.hardInitLfts_frozen hfz a ha)
  -- a node at or above `K` keeps its BC view
  have hpres : ∀ {W : PathElems} {w w' : Value}, ¬ (Q ++ [e]) <+: W → Read root W w →
      Read root' W w' → w'.toBC = w.toBC := by
    intro W w w' hnW hw₀ hw₀'
    rcases Write.read_cases hw hw₀' with ⟨-, h'⟩ | ⟨S, hS, -⟩ | ⟨S, hPS, hSne, old, hold, hwold⟩
    · rw [Read.det h' hw₀]
    · exact absurd ⟨S, hS.symm⟩ hnW
    · obtain rfl := Read.det hold hw₀
      rcases List.append_eq_append_iff.mp hPS with ⟨a', hW, he⟩ | ⟨T, hQ, hS⟩
      · -- `W` extends `Q`: then `W = Q` and the write is at `[e]`
        have ha' : a' = [] := by
          have hl := congrArg List.length he
          simp only [List.length_singleton, List.length_append] at hl
          have : S.length ≠ 0 := fun h0 => hSne (List.eq_nil_of_length_eq_zero h0)
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst ha'
        simp only [List.append_nil] at hW
        simp only [List.nil_append] at he
        subst hW he
        obtain rfl : K = old := Read.det hK hold
        exact Write.toBC_container hctK hwold
      · subst hQ hS
        obtain ⟨m, hm, hmK⟩ := hK.split
        obtain rfl : old = m := Read.det hold hm
        exact Write.toBC_through hwold hmK hctK
  by_cases hin : (Q ++ [e]) <+: (Q₀ ++ e₀ :: R)
  · -- the obligation lies in the walked content
    obtain ⟨S', hS'⟩ := hin
    rcases List.append_eq_append_iff.mp hS' with ⟨a', hQ₀, -⟩ | ⟨c'', hP, hR⟩
    · exact absurd hQ₀ (hF1 a')
    cases c'' with
    | nil => exact absurd (by simpa using hP.symm) (hF1 [])
    | cons e₁ c'' =>
    simp only [List.cons_append, List.cons.injEq] at hR
    obtain ⟨rfl, rfl⟩ := hR
    have hu₁ : Read c' S' u' := by
      have hr' : Read root' ((Q ++ [e]) ++ S') u' := by rw [hS']; exact hu''
      obtain ⟨m, hm, hr⟩ := hr'.split
      obtain rfl := Read.det hm hrc'
      exact hr
    have hfree' : root'.ForgetFreeAlong ((Q ++ [e]) ++ S') := by rw [hS']; exact hfree
    have hffc' : c'.ForgetFreeAlong S' := Value.forgetFreeAlong_append_read hfree' hrc'
    rcases t.classify hu₁ hffc' with ⟨S, hU⟩ | ⟨Qc, x, hcr, hx, hffx, hsub⟩
    swap
    · exact absurd haP (hP37b Qc x hcr hx hffx a (hsub ha))
    have hu₀c : Read c S u' := hU.read hu₁
    have hffc : c.ForgetFreeAlong S := hU.forgetFree hffc'
    have hffP : root.ForgetFreeAlong (Q ++ [e]) :=
      Write.forgetFreeAlong_back_above hw
        (fun e' S₀ h' => by simpa using congrArg List.length h')
        (Value.ForgetFreeAlong.of_append hfree')
    have hffpre : root.ForgetFreeAlong (Q₀ ++ e₀ :: (c'' ++ S)) := by
      have h₁ : root.ForgetFreeAlong ((Q ++ [e]) ++ S) :=
        Value.ForgetFreeAlong.append hffP fun w hw' => by
          obtain rfl := Read.det hw' hrc
          exact hffc
      rw [hP] at h₁
      simpa using h₁
    have hupre : Read root (Q₀ ++ e₀ :: (c'' ++ S)) u' := by
      have h₁ : Read root ((Q ++ [e]) ++ S) u' := hrc.append hu₀c
      rw [hP] at h₁
      simpa using h₁
    obtain ⟨c₀, hyc₀, hu₀⟩ := Value.orc_pre_parts hy hupre
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
      h Q₀ e₀ (c'' ++ S) y c₀ u' hvis₀ hy hct hyc₀ hu₀ hffpre hmb ⟨a, ha, haP⟩
    -- the content of `c₀` down to `c`
    have hc₀c : Read c₀ c'' c := by
      have h₁ : Read root (Q ++ [e]) c := hrc
      rw [hP] at h₁
      have h₂ : Read root ((Q₀ ++ [e₀]) ++ c'') c := by simpa using h₁
      obtain ⟨m, hm, hr⟩ := h₂.split
      have h₃ : Read root (Q₀ ++ [e₀]) c₀ := hy.append (Read.cons_iff.mpr ⟨c₀, hyc₀, .base rfl rfl⟩)
      obtain rfl := Read.det hm h₃
      exact hr
    have hc₀c' : Read c₀' c'' c' := by
      have h₁ : Read root' (Q ++ [e]) c' := hrc'
      rw [hP] at h₁
      have h₂ : Read root' ((Q₀ ++ [e₀]) ++ c'') c' := by simpa using h₁
      obtain ⟨m, hm, hr⟩ := h₂.split
      have h₃ : Read root' (Q₀ ++ [e₀]) c₀' :=
        hy'.append (Read.cons_iff.mpr ⟨c₀', hyc', .base rfl rfl⟩)
      obtain rfl := Read.det hm h₃
      exact hr
    rcases List.prefix_or_prefix_of_prefix (l₁ := R₁) (l₂ := c'') ⟨R₂, hR.symm⟩
        ⟨S, rfl⟩ with ⟨D', hD'⟩ | ⟨X, hX⟩
    · by_cases hD0 : D' = []
      · -- the cover is the content `c` itself: the walk lemma inside `c`
        subst hD0
        simp only [List.append_nil] at hD'
        subst hD'
        have hrw : Read c₀ R₁ w := hw₁
        obtain rfl : c = w := Read.det hc₀c hrw
        obtain ⟨Αc, hwfc⟩ := hwf.read hrc hD
        obtain ⟨X', X₂', w', hS'', hw', Α', inside', hf'⟩ :=
          Value.WalkTree.cover hD hU hwfc (hah.read_forgetFree hffP hrc) hffc hu₀c hnf
            ⟨[], S, c, rfl, .base rfl rfl, Α, inside, hf⟩
        exact ⟨R₁ ++ X', X₂', w', by rw [hS'']; simp, hc₀c'.append hw', Α', inside', hf'⟩
      · -- the cover lies strictly above `c`, at or below the container
        subst hD'
        obtain ⟨w', hw', -⟩ := (show Read c₀' (R₁ ++ (D' ++ S')) u' by simpa using hu').split
        have hW : ¬ (Q ++ [e]) <+: (Q₀ ++ e₀ :: R₁) := by
          rintro ⟨T, hT⟩
          rw [hP] at hT
          have := congrArg List.length hT
          simp only [List.length_append, List.length_cons] at this
          have hD'l : D'.length ≠ 0 := fun h0 => hD0 (List.eq_nil_of_length_eq_zero h0)
          omega
        have hrw : Read root (Q₀ ++ e₀ :: R₁) w :=
          hy.append (Read.cons_iff.mpr ⟨c₀, hyc₀, hw₁⟩)
        have hrw' : Read root' (Q₀ ++ e₀ :: R₁) w' :=
          hy'.append (Read.cons_iff.mpr ⟨c₀', hyc', hw'⟩)
        refine ⟨R₁, D' ++ S', w', by simp, hw', Α, inside, ?_⟩
        rw [hpres hW hrw hrw']
        exact hf
    · -- the cover lies inside `c`: the walk lemma inside `c`
      subst hX
      have hS₀ : S = X ++ R₂ := by
        have := hR
        simp only [List.append_assoc] at this
        exact List.append_cancel_left this
      have hcX : Read c X w := by
        obtain ⟨m, hm, hr⟩ := (show Read c₀ (c'' ++ X) w from hw₁).split
        obtain rfl := Read.det hm hc₀c
        exact hr
      obtain ⟨Αc, hwfc⟩ := hwf.read hrc hD
      obtain ⟨X', X₂', w', hS'', hw', Α', inside', hf'⟩ :=
        Value.WalkTree.cover hD hU hwfc (hah.read_forgetFree hffP hrc) hffc hu₀c hnf
          ⟨X, R₂, w, hS₀, hcX, Α, inside, hf⟩
      exact ⟨c'' ++ X', X₂', w', by rw [hS'']; simp, hc₀c'.append hw', Α', inside', hf'⟩
  · -- the obligation lies outside the walked content
    have hff₀ : root.ForgetFreeAlong (Q₀ ++ e₀ :: R) :=
      Write.forgetFreeAlong_back_above hw (fun e' S h' => hin ⟨e' :: S, h'.symm⟩) hfree
    obtain ⟨u, hu, hhard, hmbu⟩ : ∃ u, Read root (Q₀ ++ e₀ :: R) u ∧
        u'.hardInitLfts ⊆ u.hardInitLfts ∧
        ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
      rcases Write.read_cases hw hu'' with ⟨-, h'⟩ | ⟨S, hS, -⟩ | ⟨S, -, hSne, old, hold, hwold⟩
      · exact ⟨u', h', subset_rfl, hmb⟩
      · exact absurd ⟨S, hS.symm⟩ hin
      · cases S with
        | nil => exact absurd rfl hSne
        | cons s S =>
            refine ⟨old, hold, (hwold.hardInitLfts_cons).le, fun ℓ α₀ α τ_p_0 τ_p w hold' => ?_⟩
            obtain ⟨w', hw'⟩ := hwold.mutBorrow_cons hold'
            exact hmb _ _ _ _ _ _ hw'
    obtain ⟨c₀, hyc₀, hu₀⟩ := Value.orc_pre_parts hy hu
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
      h Q₀ e₀ R y c₀ u hvis₀ hy hct hyc₀ hu₀ hff₀ hmbu ⟨a, hhard ha, haP⟩
    subst hR
    obtain ⟨w', hw', -⟩ := hu'.split
    have hW : ¬ (Q ++ [e]) <+: (Q₀ ++ e₀ :: R₁) := fun hp =>
      hin (hp.trans ⟨R₂, by simp⟩)
    have hrw : Read root (Q₀ ++ e₀ :: R₁) w := hy.append (Read.cons_iff.mpr ⟨c₀, hyc₀, hw₁⟩)
    have hrw' : Read root' (Q₀ ++ e₀ :: R₁) w' := hy'.append (Read.cons_iff.mpr ⟨c₀', hyc', hw'⟩)
    refine ⟨R₁, R₂, w', rfl, hw', Α, inside, ?_⟩
    rw [hpres hW hrw hrw']
    exact hf

/-- **`outer_revealed_covered` across an outer-frame walk** (`reports/bc3-hcs-design-v16.md`
    §6.7, corrected by `reports/bc3-g3-refute.md`, w1 Round 26). The walk rewrites the content `c`
    of a typed container `K` of the binding at `i` into `c'`, and keeps the hidden lifetimes and
    `Γ^Ω`. P37 (b) (`hP37b`: no node the walk crosses or reaches has a hard initial lifetime
    neither frozen nor hidden) is a hypothesis; it is paper (stage 8). -/
theorem Env.OuterRevealedCovered.walk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {root root' K c c' : Value} {Q : PathElems} {e : PathElem}
    (horc : Env.OuterRevealedCovered D Δ Γ Ω) (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hl : Ω.lookup i = some root) (hK : Read root Q K)
    (hctK : K.IsContentContainer) (hKc : K.childAt e = some c)
    (hw : Write root (Q ++ [e]) c' root') (t : Value.WalkTree c c')
    (hP37b : ∀ P x, t.Crossed P → Read c P x → c.ForgetFreeAlong P →
      ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hhid : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden)
    (hW : Env.hctx Γ (Ω.update i root') = Env.hctx Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i root') := by
  intro x r' Q₀ e₀ R y' c₀' u' hmem hvis hy' hct' hyc' hu' hfree hmb ⟨a, ha, hfz, hh⟩
  have hh₀ : a ∉ Ω.hidden := fun h' => hh ((hhid a).mpr h')
  rw [hW]
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact horc x r' Q₀ e₀ R y' c₀' u' hmem₀ hvis hy' hct' hyc' hu' hfree hmb ⟨a, ha, hfz, hh₀⟩
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hpre : root.OrcCovered D Δ (Env.hctx Γ Ω) (fun a => a ∉ Γ.frozen ∧ a ∉ Ω.hidden) :=
    fun Q₀ e R y c u hv hy hct hyc hu hff hmbu hau => horc x root Q₀ e R y c u hmem₀ hv hy hct
      hyc hu hff hmbu (by obtain ⟨a, ha, h₁, h₂⟩ := hau; exact ⟨a, ha, h₁, h₂⟩)
  have hFz : ∀ a, (a ∉ Γ.frozen ∧ a ∉ Ω.hidden) → a ∉ (Env.hctx Γ Ω).frozen := by
    rintro a ⟨h₁, h₂⟩ ha
    rw [Env.hctx_frozen] at ha
    rcases Finset.mem_union.mp ha with h' | h'
    · exact h₁ h'
    · exact h₂ (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h'))
  have hmemB := Env.mem_bindings_of_mem_outFrames hmem₀
  exact Value.OrcCovered.walk hwf.declsWf hpre (hwf.bindingsWf _ hmemB) (hhw.2.2.2 _ _ hmemB)
    hFz hK hctK hKc hw t (fun P x hc hx hff a ha hP => (hP37b P x hc hx hff a ha).elim hP.1 hP.2)
    Q₀ e₀ R y' c₀' u' hvis hy' hct' hyc' hu' hfree hmb ⟨a, ha, hfz, hh₀⟩

end BorrowCheck.LLBCA

end
