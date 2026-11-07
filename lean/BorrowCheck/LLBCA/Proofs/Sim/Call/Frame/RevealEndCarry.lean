module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedEnd

/-!
# The carried covers across the writes of a callee's cleanup run

`reports/bc3-hcs-design-v16.md` §5.10, case `endStep`. A step of a callee's lifetime-ending run
may write into the frames below its caller. Each write replaces a node by one whose BC view is
below the old one, so (i) the carried covers off the written subtree survive: a cover above the
written path stays forgettable (`BC.Forgettable.write`), any other one is unchanged. (ii) The
tracked nodes at or below the written path need a cover afresh (`Env.RevealPayloadAt`): a written
leaf with no tracked hard initial lifetime has none to need, a written node keeping the tracked
hard lifetimes of the replaced one finds the replaced node's cover above it. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: the tracked nodes at or below `P` of `root`, a named binding of the frames below
    the current one of `Ω`, are covered, in `G`. -/
def Env.RevealPayloadAt (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (F : Finset Lifetime)
    (Ω : Env) (root : Value) (P : PathElems) : Prop :=
  ∀ (x : String) (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c u : Value),
    (BC.Binder.named x, root) ∈ Ω.outFrames.bindings → root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R u → root.ForgetFreeAlong (Q₀ ++ e :: R) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (∃ a ∈ u.hardInitLfts, a ∈ F) → P <+: Q₀ ++ e :: R →
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC

/-- **The carried covers across a write below a cover.** Replacing, at `P`, a node `n` by a node
    `nv` whose BC view is below `n`'s keeps the covers off the written subtree (i). A tracked node
    at or below `P` is covered afresh, or (at most `nv` itself, below a typed container above `P`)
    is a tracked node of `nv` whose cover is that of `n`, a tracked node too (ii, `hnew`). -/
theorem Env.RevealPayload.write {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular nv.toBC n.toBC)
    (hnew : ∀ (x : String) (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y' c' u' : Value),
      (BC.Binder.named x, root') ∈ (Ω.update i root').outFrames.bindings → root'.VisibleAlong Q₀ → Read root' Q₀ y' → y'.IsContentContainer →
      y'.childAt e = some c' → Read c' R u' → root'.ForgetFreeAlong (Q₀ ++ e :: R) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u'.hardInitLfts, a ∈ F) → P <+: Q₀ ++ e :: R →
      (∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
        ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC) ∨
      (¬ P <+: Q₀ ∧ (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ∃ a ∈ n.hardInitLfts, a ∈ F)) :
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hob
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hpre := Write.forgettable_pre hr hsub
  -- the tracked nodes at or below the written path
  have hbelow : P <+: Q₀ ++ e :: R → ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC := by
    intro hPZ
    rcases hnew x Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob hPZ with
      hc | ⟨hnotext, hnmb, hnob⟩
    · exact hc
    obtain ⟨S, hZS⟩ := hPZ
    have hvis₀ : root.VisibleAlong Q₀ :=
      (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
    obtain ⟨y, hy, hct₀⟩ : ∃ y, Read root Q₀ y ∧ y.IsContentContainer := by
      rcases hw.read_cases hy' with ⟨-, hs⟩ | ⟨S', hZ, -⟩ | ⟨S', -, hS', old, hold, hwo⟩
      · exact ⟨y', hs, hct⟩
      · exact absurd ⟨S', hZ.symm⟩ hnotext
      · cases S' with
        | nil => exact absurd rfl hS'
        | cons e₁ S' => exact ⟨old, hold, (hwo.isContentContainer_cons).mp hct⟩
    have hfreeP : root.ForgetFreeAlong P := by
      have h₁ : root'.ForgetFreeAlong P := by
        have h₂ : root'.ForgetFreeAlong (P ++ S) := by rw [hZS]; exact hfree
        exact h₂.of_append
      exact Write.forgetFreeAlong_back_above hw (fun e' S' h' => by
        have := congrArg List.length h'
        simp at this) h₁
    obtain ⟨RP, hPe, hRS⟩ : ∃ RP, P = Q₀ ++ e :: RP ∧ R = RP ++ S := by
      rcases List.append_eq_append_iff.mp hZS.symm with ⟨a', hQ, hX⟩ | ⟨c'', hQ, hX⟩
      · cases a' with
        | nil =>
            simp only [List.append_nil] at hQ
            exact absurd (hQ ▸ List.prefix_refl Q₀) hnotext
        | cons e' RP =>
            simp only [List.cons_append, List.cons.injEq] at hX
            obtain ⟨rfl, rfl⟩ := hX
            exact ⟨RP, hQ, rfl⟩
      · exact absurd ⟨c'', hQ.symm⟩ hnotext
    subst hPe hRS
    obtain ⟨y₂, hy₂, hrest⟩ := hr.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcn⟩ := Read.cons_iff.mp hrest
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e RP y₂ c n hmem₀ hvis₀ hy₂ hct₀
      hyc₀ hcn hfreeP hnmb hnob
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S' hS' => by
        have := congrArg List.length hS'
        simp at this)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact ⟨R₁, R₂ ++ S, w', by simp, hw', Α, inside, hf'⟩
  by_cases hPZ : P <+: Q₀ ++ e :: R
  · exact hbelow hPZ
  have hnotext : ¬ P <+: Q₀ := fun h' => hPZ (h'.trans (List.prefix_append _ _))
  have hvis₀ : root.VisibleAlong Q₀ :=
    (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
  obtain ⟨y, hy, hct₀⟩ : ∃ y, Read root Q₀ y ∧ y.IsContentContainer := by
    rcases hw.read_cases hy' with ⟨-, hs⟩ | ⟨S, hZ, -⟩ | ⟨S, -, hS, old, hold, hwo⟩
    · exact ⟨y', hs, hct⟩
    · exact absurd ⟨S, hZ.symm⟩ hnotext
    · cases S with
      | nil => exact absurd rfl hS
      | cons e₁ S => exact ⟨old, hold, (hwo.isContentContainer_cons).mp hct⟩
  have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  rcases hw.read_cases hZ with ⟨hd, hu₀⟩ | ⟨S, hZS, -⟩ | ⟨S, hPS, hS, old, hold, hwo⟩
  · -- the node is off the written path
    obtain ⟨y₂, hy₂, hrest⟩ := hu₀.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
    have hfree₀ := Write.forgetFreeAlong_back_above hw
      (fun e' S hS => hd.1 ⟨e' :: S, hS.symm⟩) hfree
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y₂ c u' hmem₀ hvis₀ hy₂ hct₀
      hyc₀ hcu hfree₀ hmb hob
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S hS => hd.1 ⟨e' :: S ++ R₂, by rw [← List.append_assoc, ← hS]; simp⟩)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact ⟨R₁, R₂, w', rfl, hw', Α, inside, hf'⟩
  · exact absurd ⟨S, hZS.symm⟩ hPZ
  · -- a strict ancestor of the written node
    cases S with
    | nil => exact absurd rfl hS
    | cons e₁ S =>
    have hfree₀ := Write.forgetFreeAlong_back_above hw (fun e' S' h' => by
      have := congrArg List.length h'
      rw [hPS] at this
      simp at this) hfree
    obtain ⟨y₂, hy₂, hrest⟩ := hold.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
    have hmb₀ : ∀ ℓ α₀ α τ_p_0 τ_p w, old ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
      intro ℓ α₀ α τ_p_0 τ_p w hu'
      obtain ⟨w', rfl⟩ := hwo.mutBorrow_cons hu'
      exact hmb _ _ _ _ _ _ rfl
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y₂ c old hmem₀ hvis₀ hy₂
      hct₀ hyc₀ hcu hfree₀ hmb₀ (by
        obtain ⟨a, ha, haF⟩ := hob
        exact ⟨a, hwo.hardInitLfts_cons ▸ ha, haF⟩)
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S' hS' => by
        have := congrArg List.length hS'
        rw [hPS] at this
        simp at this)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact ⟨R₁, R₂, w', rfl, hw', Α, inside, hf'⟩

/-- (ii) for a written value with no typed container whose tracked nodes have their tracked
    hard initial lifetimes among those of the replaced node, when that node is no mutable borrow:
    they are covered by the replaced node's cover. -/
theorem Env.RevealPayload.write_within {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular nv.toBC n.toBC)
    (hnc : ∀ S u, Read nv S u → ¬ u.IsContentContainer)
    (hhard : ∀ S u, Read nv S u → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u.hardInitLfts, a ∈ F) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ∃ a ∈ n.hardInitLfts, a ∈ F) :
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  refine h.write hl hr hw hsub fun _ Q₀ e R y' c' u' _ _ hy' hct hyc hu _ hmb hob hPZ => .inr ?_
  have hnotext : ¬ P <+: Q₀ := by
    rintro ⟨S, rfl⟩
    obtain ⟨m, hm, hmS⟩ := hy'.split
    obtain rfl : m = nv := Read.det hm hw.readback
    exact hnc S y' hmS hct
  obtain ⟨S, hZS⟩ := hPZ
  have hu' : Read nv S u' := by
    have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
    rw [← hZS] at hZ
    obtain ⟨m, hm, hmS⟩ := hZ.split
    obtain rfl : m = nv := Read.det hm hw.readback
    exact hmS
  exact ⟨hnotext, hhard S u' hu' hmb hob⟩

/-- The only node of a childless value is itself. -/
theorem _root_.BorrowCheck.LLBCA.Read.of_childless {v u : Value} {S : PathElems} (hleaf : ∀ e, v.childAt e = none)
    (h : Read v S u) : u = v := by
  cases S with
  | nil => exact Read.det h (.base rfl rfl)
  | cons e S =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp h
      rw [hleaf] at hd
      cases hd

/-- `Env.RevealPayload.write_within` for a written leaf. -/
theorem Env.RevealPayload.write_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular nv.toBC n.toBC)
    (hleaf : ∀ e, nv.childAt e = none) (hnc : ¬ nv.IsContentContainer)
    (hhard : (∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ nv.hardInitLfts, a ∈ F) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ∃ a ∈ n.hardInitLfts, a ∈ F) :
    Env.RevealPayload D Δ G F (Ω.update i root') :=
  h.write_within hl hr hw hsub (fun _ _ hS => (Read.of_childless hleaf hS) ▸ hnc)
    fun _ _ hS => (Read.of_childless hleaf hS) ▸ hhard

/-- The payload across an environment write, at a value of the written binding. -/
theorem Env.RevealPayload.envWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hstep : ∀ root root', Ω.lookup π.pos = some root → Read root π.projs n →
      Write root π.projs nv root' → Env.RevealPayload D Δ G F (Ω.update π.pos root')) :
    Env.RevealPayload D Δ G F Ω' := by
  obtain ⟨hl, hwr, hΩ⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  have heq := Option.some.inj (hl'.symm.trans hl)
  subst heq
  rw [hΩ]
  exact hstep _ _ hl hrd hwr

/-- `Env.RevealPayload.write_within` across an environment write. -/
theorem Env.RevealPayload.envWrite_within {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (h : Env.RevealPayload D Δ G F Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α nv.toBC n.toBC)
    (hnc : ∀ S u, Read nv S u → ¬ u.IsContentContainer)
    (hhard : ∀ S u, Read nv S u → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u.hardInitLfts, a ∈ F) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ∃ a ∈ n.hardInitLfts, a ∈ F) :
    Env.RevealPayload D Δ G F Ω' :=
  Env.RevealPayload.envWrite hr hw fun _ _ hl hrd hwr => h.write_within hl hrd hwr hsub hnc hhard

/-- `Env.RevealPayload.envWrite_within` for a written leaf with no hard initial lifetime. -/
theorem Env.RevealPayload.envWrite_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (h : Env.RevealPayload D Δ G F Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α nv.toBC n.toBC)
    (hleaf : ∀ e, nv.childAt e = none) (hnc : ¬ nv.IsContentContainer)
    (hhard : nv.hardInitLfts = ∅) :
    Env.RevealPayload D Δ G F Ω' :=
  Env.RevealPayload.envWrite hr hw fun _ _ hl hrd hwr =>
    h.write_leaf hl hrd hwr hsub hleaf hnc fun _ ⟨a, ha, _⟩ => by simp [hhard] at ha

/-- `Env.RevealPayload.envWrite_within` for a written leaf keeping the hard initial lifetimes of
    the replaced node, no mutable borrow. -/
theorem Env.RevealPayload.envWrite_leaf_same {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (h : Env.RevealPayload D Δ G F Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α nv.toBC n.toBC)
    (hleaf : ∀ e, nv.childAt e = none) (hnc : ¬ nv.IsContentContainer)
    (hhard : nv.hardInitLfts ⊆ n.hardInitLfts)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.RevealPayload D Δ G F Ω' :=
  Env.RevealPayload.envWrite hr hw fun _ _ hl hrd hwr =>
    h.write_leaf hl hrd hwr hsub hleaf hnc fun _ ⟨a, ha, haF⟩ => ⟨hmb, a, hhard ha, haF⟩

/-- Every node of `v` has its hard initial lifetimes in `K` and is no typed container. -/
def _root_.BorrowCheck.LLBCA.Value.HardIn (K : Finset Lifetime) (v : Value) : Prop :=
  ∀ S u, Read v S u → u.hardInitLfts ⊆ K ∧ ¬ u.IsContentContainer

theorem _root_.BorrowCheck.LLBCA.Value.HardIn.of_children {K : Finset Lifetime} {v : Value} (hv : v.hardInitLfts ⊆ K)
    (hnc : ¬ v.IsContentContainer) (hc : ∀ e c, v.childAt e = some c → c.HardIn K) :
    v.HardIn K := by
  intro S u hS
  cases S with
  | nil =>
      obtain rfl : u = v := Read.det hS (.base rfl rfl)
      exact ⟨hv, hnc⟩
  | cons e S =>
      obtain ⟨c, hce, hcu⟩ := Read.cons_iff.mp hS
      exact hc e c hce S u hcu

theorem _root_.BorrowCheck.LLBCA.Value.HardIn.of_leaf {K : Finset Lifetime} {v : Value} (hv : v.hardInitLfts ⊆ K)
    (hnc : ¬ v.IsContentContainer) (hl : ∀ e, v.childAt e = none) : v.HardIn K :=
  .of_children hv hnc fun e c hc => by rw [hl] at hc; cases hc

/-- `Env.RevealPayload.envWrite_within` for a written value whose nodes have their hard initial
    lifetimes among those of the replaced node, no mutable borrow. -/
theorem Env.RevealPayload.envWrite_hardIn {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (h : Env.RevealPayload D Δ G F Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α nv.toBC n.toBC) (hin : nv.HardIn n.hardInitLfts)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.RevealPayload D Δ G F Ω' :=
  h.envWrite_within hr hw hsub (fun S u hS => (hin S u hS).2)
    fun S u hS _ ⟨a, ha, haF⟩ => ⟨hmb, a, (hin S u hS).1 ha, haF⟩

/-- The subtyping of a written node against the replaced one, its nodes fixed by the read and the
    write. -/
theorem EnvWrite.subtype_at {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {G : BC.LftCtx}
    {Ω Ω₁ : Env} {π : Path} {n nv : Value} (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω₁)
    (h : EnvRead Ω π n → EnvWrite Ω π nv Ω₁ → ∀ Α, BC.Subtype D Δ G Α nv.toBC n.toBC) :
    ∀ Α, BC.Subtype D Δ G Α nv.toBC n.toBC :=
  h hr hw

/-- The `LftLe` premises of the writes that end a current lifetime. -/
theorem BC.LftLe.endLft_le {Γ Γ' : BC.LftCtx} (α : Option Lifetime) (h : BC.Ctx.Le Γ Γ') :
    BC.LftLe Γ' (Γ.endLft α) α ∧ BC.LftLe Γ' α (Γ.endLft α) := by
  unfold BC.LftCtx.endLft
  split
  · exact ⟨.deadLe .empty, .deadLe (h.lftDead ‹_›)⟩
  · exact ⟨.refl rfl, .refl rfl⟩

/-- The loan side of ReorgEnd-ReservedBorrow-Activate keeps the hard initial lifetimes of the
    reserved loan, and has no typed container. -/
theorem Value.resActivate_loan_hardIn {res_l vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Value} {τ_s_l : List BC.Value} {v_c : Value} :
    (if res_l then
        Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).HardIn
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts := by
  have hK : β₀ ∈ (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts := by
    cases res_l <;> simp [Value.hardInitLfts]
  have hml : ∀ b β, (Value.mutLoan b ℓ β₀ β τ_f_l τ_s_l).HardIn
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts :=
    fun _ _ => .of_leaf (by simpa [Value.hardInitLfts] using hK) (by simp [Value.IsContentContainer])
      (fun e => by cases e <;> rfl)
  have hfml : ∀ {K v}, Value.HardIn K v → (Value.fakeMutLoan none v).HardIn K :=
    fun hv => .of_children (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
      fun e c hc => by cases e <;> simp [Value.childAt] at hc; subst hc; exact hv
  have harl : ∀ {K v}, Value.HardIn K v → (Value.activatedResLoan α_l τ_p_l v_c.toBC β_l
      (latestFuture τ_f_l τ_s_l) v).HardIn K :=
    fun hv => .of_children (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
      fun e c hc => by cases e <;> simp [Value.childAt] at hc; subst hc; exact hv
  have hinner : (if vis && β_l.isNone then
      Value.fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l).HardIn
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts := by
    split
    · exact hfml (hml _ _)
    · exact hml _ _
  split
  · exact harl hinner
  · exact hinner

/-- Proof-only: the tracked nodes at or below the projections of `π` in the frames below the
    current one, at every depth, in the state `Ω'` a step from `Ω` reaches, for the tracked sets
    of the carry from `Ω` (the counterpart of `Env.KillCarryBelow`). -/
def Env.RevealCarryBelow (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Finset Lifetime) (Ξ : BC.LftCtx)
    (Ω Ω' : Env) (π : Path) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L →
    Env.RevealPayload D Δ (Ξ.thaw.extend Ω.hidden []) F (Env.outFrames^[k + 1] Ω) →
    ∀ π' : Path, π'.pos + Env.outOffset (k + 1) Ω = π.pos → π'.projs = π.projs →
      ∀ root', (Env.outFrames^[k + 1] Ω').lookup π'.pos = some root' →
        Env.RevealPayloadAt D Δ (Ξ.thaw.extend Ω.hidden []) F (Env.outFrames^[k + 1] Ω') root'
          π'.projs

/-- **The carry across a write keeping the hidden lifetimes**, given the step on the frames at
    the depth of the write, in the context of the source. -/
theorem Env.RevealCarry.of_write {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} {π : Path} {old new : Value} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hstep : ∀ (k : Nat) (F : Finset Lifetime) (π' : Path), F ⊆ L →
      π'.pos + Env.outOffset (k + 1) Ω = π.pos → π'.projs = π.projs →
      EnvRead (Env.outFrames^[k + 1] Ω) π' old →
      EnvWrite (Env.outFrames^[k + 1] Ω) π' new (Env.outFrames^[k + 1] Ω') →
      Env.RevealPayload D Δ (Ξ.thaw.extend Ω.hidden []) F (Env.outFrames^[k + 1] Ω) →
      Env.RevealPayload D Δ (Ξ.thaw.extend Ω.hidden []) F (Env.outFrames^[k + 1] Ω')) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F hF hk
  have hle := BC.Ctx.Le.extend_nil_subset Ξ.thaw hhid
  rcases EnvWrite.iterate_outFrames_offset hr hw (k + 1) with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact hk.mono hle (Finset.Subset.refl _)
  · exact (hstep k F π' hF hp hq hr' hw' hk).mono hle (Finset.Subset.refl _)

/-- The payload across a write whose tracked nodes at or below the written path are covered. -/
theorem Env.RevealPayload.envWrite_below {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (h : Env.RevealPayload D Δ G F Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α nv.toBC n.toBC)
    (hin : ∀ root', Ω'.lookup π.pos = some root' →
      Env.RevealPayloadAt D Δ G F Ω' root' π.projs) :
    Env.RevealPayload D Δ G F Ω' := by
  obtain ⟨hl₀, hwr₀, hΩ₀⟩ := hw
  refine Env.RevealPayload.envWrite hr ⟨hl₀, hwr₀, hΩ₀⟩ fun root root' hl hrd hwr => ?_
  have hroot := Option.some.inj (hl₀.symm.trans hl)
  subst hroot
  obtain rfl := Write.det hwr₀ hwr
  subst hΩ₀
  exact h.write hl hrd hwr hsub fun x Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob hPZ =>
    .inl (hin _ (Env.lookup_update_self hl) x Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb
      hob hPZ)

/-- **The carry across a step made of one lowering write**, given the tracked nodes below it. -/
theorem Env.RevealCarry.one_write {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Ξ.thaw.extend Ω.hidden []) Α new.toBC old.toBC)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hin : Env.RevealCarryBelow D Δ L Ξ Ω Ω' π) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw hhid fun k F π' hF hp hq hr' hw' h =>
    h.envWrite_below hr' hw' hsub fun root' hl => hin k F hF h π' hp hq root' hl

/-- **The carry across a step made of two lowering writes**, the first one keeping the carried
    covers (`hstep₀`), given the tracked nodes below the second one. -/
theorem Env.RevealCarry.two_writes {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω₁ Ω' : Env} {π₀ π₁ : Path} {old₀ new₀ old₁ new₁ : Value}
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hstep₀ : ∀ (F : Finset Lifetime) (E E' : Env) (π' : Path), EnvRead E π' old₀ →
      EnvWrite E π' new₀ E' → Env.RevealPayload D Δ (Ξ.thaw.extend Ω.hidden []) F E →
      Env.RevealPayload D Δ (Ξ.thaw.extend Ω.hidden []) F E')
    (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω')
    (hsub₁ : ∀ Α, BC.Subtype D Δ.toBC (Ξ.thaw.extend Ω.hidden []) Α new₁.toBC old₁.toBC)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hin : Env.RevealCarryBelow D Δ L Ξ Ω Ω' π₁) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F hF hk
  have hle := BC.Ctx.Le.extend_nil_subset Ξ.thaw hhid
  have h₁ : Env.RevealPayload D Δ (Ξ.thaw.extend Ω.hidden []) F (Env.outFrames^[k + 1] Ω₁) := by
    rcases EnvWrite.iterate_outFrames_offset hr₀ hw₀ (k + 1) with heq | ⟨π', -, -, hr', hw'⟩
    · rw [heq]
      exact hk
    · exact hstep₀ F _ _ π' hr' hw' hk
  refine Env.RevealPayload.mono ?_ hle (Finset.Subset.refl _)
  rcases EnvWrite.iterate_outFrames_offset hr₁ hw₁ (k + 1) with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact h₁
  · refine h₁.envWrite_below hr' hw' hsub₁ fun root' hl => hin k F hF hk π' ?_ hq root' hl
    rw [← EnvWrite.outOffset_eq hw₀ (k + 1)]
    exact hp

end BorrowCheck.LLBCA.Call

end
