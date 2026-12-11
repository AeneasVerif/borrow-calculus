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
    (BC.Binder.named x, root) ∈ Ω.outFrames.bindings → root.VisibleAlong Q₀ → Read root Q₀ y →
    y.IsContentContainer → y.childAt e = some c →
    Read c R u → root.ForgetFreeAlong (Q₀ ++ e :: R) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (∃ a ∈ u.hardInitLfts, a ∈ F) → P <+: Q₀ ++ e :: R →
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC

/-- `Write.forgettable_pre` for a write keeping the BC view of the written node: no well-formedness
    of the sets of variants is needed (`Write.toBC_congr`). -/
theorem Write.forgettable_pre_eq {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {root n nv : Value} {P : PathElems} (hr : Read root P n) (heq : nv.toBC = n.toBC) :
    ∀ (R T : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool), P = R ++ T →
      Read root R x → Write x T nv x' →
      BC.Forgettable D Δ Γ Α inside x.toBC → BC.Forgettable D Δ Γ Α inside x'.toBC := by
  intro R T x x' Α inside hT hx hwx hf
  subst hT
  obtain ⟨m, hm, hmT⟩ := hr.split
  obtain rfl : m = x := Read.det hm hx
  rw [Write.toBC_congr hwx hmT heq]
  exact hf

/-- `Write.forgettable_pre` from either the well-formedness of the sets of variants of the root or
    a write keeping the BC view of the written node. -/
theorem Write.forgettable_pre_or {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {root n nv : Value} {P : PathElems} (hr : Read root P n)
    (hsub : ∀ Α, BC.SubtypeM D Δ Γ Α .regular nv.toBC n.toBC)
    (hvw : root.VariantsWf D Δ ∨ nv.toBC = n.toBC) :
    ∀ (R T : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool), P = R ++ T →
      Read root R x → Write x T nv x' →
      BC.Forgettable D Δ Γ Α inside x.toBC → BC.Forgettable D Δ Γ Α inside x'.toBC := by
  rcases hvw with hvw | heq
  · exact Write.forgettable_pre hr hsub hvw
  · exact Write.forgettable_pre_eq hr heq

/-- **The carried covers across a write below a cover.** Replacing, at `P`, a node `n` by a node
    `nv` whose BC view is below `n`'s keeps the covers off the written subtree (i). A tracked node
    at or below `P` is covered afresh, or (at most `nv` itself, below a typed container above `P`)
    is a tracked node of `nv` whose cover is that of `n`, a tracked node too (ii, `hnew`). -/
theorem Env.RevealPayload.write {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root)
    (hvw : Env.VariantsWf D Δ Ω ∨ nv.toBC = n.toBC)
    (hr : Read root P n) (hw : Write root P nv root')
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular nv.toBC n.toBC)
    (hnew : ∀ (x : String) (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y' c' u' : Value),
      (BC.Binder.named x, root') ∈ (Ω.update i root').outFrames.bindings →
      (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
      root'.VisibleAlong Q₀ → Read root' Q₀ y' → y'.IsContentContainer →
      y'.childAt e = some c' → Read c' R u' → root'.ForgetFreeAlong (Q₀ ++ e :: R) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u'.hardInitLfts, a ∈ F) → P <+: Q₀ ++ e :: R →
      (∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
        ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC) ∨
      (¬ P <+: Q₀ ∧ ∀ (y c : Value) (RP : PathElems),
        (BC.Binder.named x, root) ∈ Ω.outFrames.bindings → root.VisibleAlong Q₀ →
        Read root Q₀ y → y.IsContentContainer → y.childAt e = some c → Read c RP n →
        root.ForgetFreeAlong (Q₀ ++ e :: RP) → P = Q₀ ++ e :: RP →
        ∃ R₁ R₂ w, RP = R₁ ++ R₂ ∧ Read c R₁ w ∧
          ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC)):
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hob
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hpre := Write.forgettable_pre_or hr hsub (hvw.imp_left (·.root hl))
  -- the tracked nodes at or below the written path
  have hbelow : P <+: Q₀ ++ e :: R → ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC := by
    intro hPZ
    rcases hnew x Q₀ e R y' c' u' hmem hmem₀ hvis hy' hct hyc hu hfree hmb hob hPZ with
      hc | ⟨hnotext, hcovn⟩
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
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := hcovn y₂ c RP hmem₀ hvis₀ hy₂ hct₀
      hyc₀ hcn hfreeP rfl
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
    (hvw : Env.VariantsWf D Δ Ω ∨ nv.toBC = n.toBC)
    (hr : Read root P n) (hw : Write root P nv root')
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular nv.toBC n.toBC)
    (hnc : ∀ S u, Read nv S u → nv.ForgetFreeAlong S → u.IsContentContainer →
      ∀ x, (BC.Binder.named x, root) ∈ Ω.outFrames.bindings → ¬ root.VisibleAlong P)
    (hhard : ∀ S u, Read nv S u → nv.ForgetFreeAlong S →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u.hardInitLfts, a ∈ F) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ∃ a ∈ n.hardInitLfts, a ∈ F) :
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  refine h.write hl hvw hr hw hsub fun x Q₀ e R y' c' u' _ hmem₀ hvis' hy' hct hyc hu hfree hmb hob
    hPZ => .inr ?_
  have hnotext : ¬ P <+: Q₀ := by
    rintro ⟨S, rfl⟩
    obtain ⟨m, hm, hmS⟩ := hy'.split
    obtain rfl : m = nv := Read.det hm hw.readback
    refine hnc S y' hmS (Value.forgetFreeAlong_append_read
      (Value.ForgetFreeAlong.of_append (A := P ++ S) (B := e :: R) hfree) hw.readback) hct x
      hmem₀ ?_
    exact (Write.visibleAlong_iff hw P (fun e' S' h' => by
      have := congrArg List.length h'
      simp at this)).mp hvis'.of_append
  obtain ⟨S, hZS⟩ := hPZ
  have hu' : Read nv S u' := by
    have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
    rw [← hZS] at hZ
    obtain ⟨m, hm, hmS⟩ := hZ.split
    obtain rfl : m = nv := Read.det hm hw.readback
    exact hmS
  have hfS : nv.ForgetFreeAlong S :=
    Value.forgetFreeAlong_append_read (hZS ▸ hfree) hw.readback
  obtain ⟨hnmb, hnob⟩ := hhard S u' hu' hfS hmb hob
  exact ⟨hnotext, fun y c RP hmem hvis hy hct hyc hcn hfree _ =>
    h x root Q₀ e RP y c n hmem hvis hy hct hyc hcn hfree hnmb hnob⟩

/-- Back through a head swap keeping the visible children, a visible path stays visible. -/
theorem _root_.BorrowCheck.LLBCA.Write.visibleAlong_back_swap {v v' n nv : Value}
    {P : PathElems} (hw : Write v P nv v') (hr : Read v P n)
    (hvc : ∀ e c, nv.visibleChildAt e = some c → n.visibleChildAt e = some c) (Q : PathElems)
    (hv : v'.VisibleAlong Q) : v.VisibleAlong Q := by
  by_cases hQ : ∃ e S, Q = P ++ e :: S
  · obtain ⟨e₁, S, rfl⟩ := hQ
    have hPv : v.VisibleAlong P := (Write.visibleAlong_iff hw P (fun e' S' h' => by
      have := congrArg List.length h'
      simp at this)).mp hv.of_append
    obtain ⟨d, hd, hdS⟩ := Value.visibleAlong_cons.mp
      (Value.visibleAlong_append_read hv hw.readback)
    exact hPv.append hr (Value.visibleAlong_cons.mpr ⟨d, hvc _ _ hd, hdS⟩)
  · exact (Write.visibleAlong_iff hw Q fun e S h => hQ ⟨e, S, h⟩).mp hv

/-- **The carried covers across a head swap** (`Env.OuterRevealedCovered.swap_of`): replacing a node
    `n` by a node `nv` with the same children, the visible children, typed-container status and
    forgettability sources of `n` at most, the tracked hard lifetimes of `n` at least, and a BC view
    below `n`'s. -/
theorem Env.RevealPayload.swap {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root) (hvw : Env.VariantsWf D Δ Ω)
    (hr : Read root P n) (hw : Write root P nv root')
    (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hvc : ∀ e c, nv.visibleChildAt e = some c → n.visibleChildAt e = some c)
    (hct : nv.IsContentContainer → n.IsContentContainer)
    (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none)
    (hhard : ∀ a ∈ nv.hardInitLfts, a ∈ F → a ∈ n.hardInitLfts)
    (hmb : (∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular nv.toBC n.toBC) :
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct' hyc hu hfree hmb' ⟨a, ha, haF⟩
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct' hyc hu hfree hmb' ⟨a, ha, haF⟩
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hpre := Write.forgettable_pre hr hsub (hvw.root hl)
  have hvis₀ := Write.visibleAlong_back_swap hw hr hvc Q₀ hvis
  obtain ⟨y, hy, hyy⟩ := Write.read_back_swap hw hr hchild hy'
  have hct₀ : y.IsContentContainer := by
    rcases hyy with rfl | ⟨hQ, rfl⟩ | ⟨T, hT, -, hwT⟩
    · exact hct'
    · subst hQ
      obtain rfl : y = n := Read.det hy hr
      exact hct hct'
    · cases T with
      | nil => exact absurd rfl hT
      | cons e₁ T => exact (hwT.isContentContainer_cons).mp hct'
  have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  obtain ⟨u, hu₀, huu⟩ := Write.read_back_swap hw hr hchild hZ
  obtain ⟨y₂, hy₂, hrest⟩ := hu₀.split
  have hy₂y : y₂ = y := Read.det hy₂ hy
  subst y₂
  obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
  have hfacts : a ∈ u.hardInitLfts ∧ ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    rcases huu with rfl | ⟨hZP, rfl⟩ | ⟨T, hT, -, hwT⟩
    · exact ⟨ha, hmb'⟩
    · rw [hZP] at hu₀
      obtain rfl : u = n := Read.det hu₀ hr
      exact ⟨hhard a ha haF, hmb hmb'⟩
    · cases T with
      | nil => exact absurd rfl hT
      | cons e₁ T =>
          refine ⟨hwT.hardInitLfts_cons ▸ ha, fun ℓ α₀ α τ_p_0 τ_p w hu => ?_⟩
          obtain ⟨w', rfl⟩ := hwT.mutBorrow_cons hu
          exact hmb' _ _ _ _ _ _ rfl
  have hfree₀ := Write.forgetFreeAlong_back_swap hchild hfs hw hr hfree
  obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y c u hmem₀ hvis₀ hy hct₀ hyc₀
    hcu hfree₀ hfacts.2 ⟨a, hfacts.1, haF⟩
  obtain ⟨w', hw', hf'⟩ := Write.read_fwd_swap_of
    (Q := BC.Forgettable D Δ.toBC G Α inside) hw hr hchild
    (fun T x x' hT hx hwx => hpre _ T x x' Α inside hT hx hwx)
    (hy.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
  obtain ⟨y₃, hy₃, hrest'⟩ := hw'.split
  obtain rfl : y₃ = y' := Read.det hy₃ hy'
  obtain ⟨c₃, hc₃, hcw⟩ := Read.cons_iff.mp hrest'
  obtain rfl : c₃ = c' := Option.some.inj (hc₃.symm.trans hyc)
  exact ⟨R₁, R₂, w', hR, hcw, Α, inside, hf'⟩

/-- **The carried covers across a relabel** (`Env.OuterRevealedCoveredAt.write_relabel`): `n`
    replaced by `nv` with the only child `c₀` of `n` at `e₀` moved to `e₁`, at an invisible path or
    between typed containers. -/
theorem Env.RevealPayload.relabel {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root) (hvw : Env.VariantsWf D Δ Ω)
    (hr : Read root P n) (hw : Write root P nv root')
    (hP : ∀ x, (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
      ¬ root.VisibleAlong P ∨ (n.IsContentContainer ∧ nv.IsContentContainer))
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular nv.toBC n.toBC)
    {e₀ e₁ : PathElem} {c₀ : Value} (hn0 : n.childAt e₀ = some c₀)
    (hnv : ∀ e d, nv.childAt e = some d → e = e₁ ∧ d = c₀)
    (hfs : nv.forgetSourceAt e₁ = none → n.forgetSourceAt e₀ = none)
    (hhard : nv.hardInitLfts = ∅) :
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob
  have hcov : ∀ {R₁ R₂ : PathElems} {w : Value} {Α : BC.LftSet} {inside : Bool},
      R = R₁ ++ R₂ → Read c' R₁ w →
      BC.Forgettable D Δ.toBC G Α inside w.toBC →
      ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧ ∃ Α inside,
        BC.Forgettable D Δ.toBC G Α inside w.toBC :=
    fun {R₁ R₂ w Α inside} hR hw₁ hf => ⟨R₁, R₂, w, hR, hw₁, Α, inside, by
      exact hf⟩
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
      h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hob
    exact hcov hR hw₁ hf
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hpre := Write.forgettable_pre hr hsub (hvw.root hl)
  have hvisP : root'.VisibleAlong P → root.VisibleAlong P := (Write.visibleAlong_iff hw P
    (fun e' S' he' => by
      have := congrArg List.length he'
      simp at this)).mp
  by_cases hPQ : P <+: Q₀
  · -- the typed container is the written node itself, and `P` is visible
    obtain ⟨S, rfl⟩ := hPQ
    have hPv := hvisP hvis.of_append
    obtain ⟨hcn, hcnv⟩ := (hP x hmem₀).resolve_left (not_not_intro hPv)
    obtain ⟨m, hm, hmS⟩ := hy'.split
    obtain rfl : m = nv := Read.det hm hw.readback
    cases S with
    | cons e₂ S =>
        obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hm)
        rw [hcnv.visibleChildAt] at hd
        cases hd
    | nil =>
    obtain rfl : y' = m := Read.det hmS (.base rfl rfl)
    obtain ⟨he, hc⟩ := hnv e c' hyc
    subst he
    rw [hc] at hu
    have hfree₀ : root.ForgetFreeAlong ((P ++ []) ++ e₀ :: R) := by
      simp only [List.append_nil] at hfree ⊢
      have hPf : root.ForgetFreeAlong P := Write.forgetFreeAlong_back_above hw (fun e' S' h' => by
        have := congrArg List.length h'
        simp at this) hfree.of_append
      refine hPf.append fun w hw' => ?_
      obtain rfl : w = n := Read.det hw' hr
      have h₁ := Value.forgetFreeAlong_append_read hfree hw.readback
      exact ⟨hfs h₁.1, fun c₁ hc₁ => by
        rw [hn0] at hc₁
        cases hc₁
        exact h₁.2 _ (hc ▸ hyc)⟩
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root (P ++ []) e₀ R n c₀ u' hmem₀
      (by simpa using hPv) (by simpa using hr) hcn hn0 hu hfree₀ hmb hob
    exact hcov hR (hc ▸ hw₁) hf
  have hnotext : ¬ P <+: Q₀ := hPQ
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
  rcases hw.read_cases hZ with ⟨hd, hu₀⟩ | ⟨S, hZS, hnS⟩ | ⟨S, hPS, hS, old, hold, hwo⟩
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
    exact hcov rfl hw' hf'
  · -- a node of `nv`: its content, moved from `e₀` to `e₁`
    cases S with
    | nil =>
        obtain rfl : u' = nv := Read.det hnS (.base rfl rfl)
        obtain ⟨a, ha, -⟩ := hob
        rw [hhard] at ha
        simp at ha
    | cons e' S₁ =>
    obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hnS
    obtain ⟨rfl, rfl⟩ := hnv e' d hd
    have hfreeP : root.ForgetFreeAlong P := by
      have h₁ : root'.ForgetFreeAlong P := by
        rw [List.append_cons] at hZS
        exact (hZS ▸ (show root'.ForgetFreeAlong (Q₀ ++ [e] ++ R) by simpa using hfree)).of_append
      exact Write.forgetFreeAlong_back_above hw (fun e' S h' => by
        have := congrArg List.length h'
        simp at this) h₁
    have hnvfree : nv.ForgetFreeAlong (e' :: S₁) := by
      have h₁ : root'.ForgetFreeAlong (P ++ e' :: S₁) := by
        rw [← hZS]; exact hfree
      exact Value.forgetFreeAlong_append_read h₁ hw.readback
    obtain ⟨RP, hPe, hRS⟩ : ∃ RP, P = Q₀ ++ e :: RP ∧ R = RP ++ e' :: S₁ := by
      rcases List.append_eq_append_iff.mp hZS with ⟨a', hQ, hX⟩ | ⟨c'', hQ, hX⟩
      · cases a' with
        | nil =>
            simp only [List.append_nil] at hQ
            exact absurd (hQ ▸ List.prefix_refl Q₀) hnotext
        | cons e'' RP =>
            simp only [List.cons_append, List.cons.injEq] at hX
            obtain ⟨rfl, rfl⟩ := hX
            exact ⟨RP, hQ, rfl⟩
      · exact absurd ⟨c'', hQ.symm⟩ hnotext
    subst hPe hRS
    obtain ⟨y₂, hy₂, hrest⟩ := hr.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcn⟩ := Read.cons_iff.mp hrest
    have hu₀ : Read c (RP ++ e₀ :: S₁) u' := hcn.append (Read.cons_iff.mpr ⟨d, hn0, hdS⟩)
    have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: (RP ++ e₀ :: S₁)) := by
      have heq : Q₀ ++ e :: (RP ++ e₀ :: S₁) = (Q₀ ++ e :: RP) ++ e₀ :: S₁ := by simp
      rw [heq]
      refine hfreeP.append fun w hw' => ?_
      obtain rfl : w = n := Read.det hw' hr
      refine ⟨hfs hnvfree.1, fun c₁ hc₁ => ?_⟩
      rw [hn0] at hc₁
      cases hc₁
      exact hnvfree.2 d hd
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e (RP ++ e₀ :: S₁) y₂ c u' hmem₀
      hvis₀ hy₂ hct₀ hyc₀ hu₀ hfree₀ hmb hob
    rcases List.prefix_or_prefix_of_prefix ⟨R₂, hR.symm⟩ (List.prefix_append RP (e₀ :: S₁)) with
      ⟨U, rfl⟩ | ⟨W, hW⟩
    · obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
        (fun e'' S' hS' => by
          have := congrArg List.length hS'
          simp at this)
        (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
      exact hcov (R₂ := U ++ e' :: S₁) (by simp) hw' hf'
    · subst hW
      rw [List.append_assoc] at hR
      have hWR : e₀ :: S₁ = W ++ R₂ := List.append_cancel_left hR
      cases W with
      | nil =>
          obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := RP)
            (fun e'' S' hS' => by
              have := congrArg List.length hS'
              simp at this)
            (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, by simpa using hw₁⟩)) hf
          exact hcov (R₂ := e' :: S₁) rfl hw' hf'
      | cons e'' S₃ =>
          simp only [List.cons_append, List.cons.injEq] at hWR
          obtain ⟨rfl, rfl⟩ := hWR
          obtain ⟨m, hm, hmw⟩ := hw₁.split
          obtain rfl : m = n := Read.det hm hcn
          obtain ⟨d', hd', hdw⟩ := Read.cons_iff.mp hmw
          obtain rfl : d' = d := Option.some.inj (hd'.symm.trans hn0)
          have hP' : Read root' (Q₀ ++ e :: RP) nv := hw.readback
          obtain ⟨y₃, hy₃, hrest'⟩ := hP'.split
          obtain rfl : y₃ = y' := Read.det hy₃ hy'
          obtain ⟨c₃, hc₃, hcnv⟩ := Read.cons_iff.mp hrest'
          obtain rfl : c₃ = c' := Option.some.inj (hc₃.symm.trans hyc)
          exact hcov (R₁ := RP ++ e' :: S₃) (R₂ := R₂) (by simp)
            (hcnv.append (Read.cons_iff.mpr ⟨d', hd, hdw⟩)) hf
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
        obtain ⟨a, ha, hq⟩ := hob
        exact ⟨a, hwo.hardInitLfts_cons ▸ ha, hq⟩)
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S' hS' => by
        have := congrArg List.length hS'
        rw [hPS] at this
        simp at this)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact hcov rfl hw' hf'

/-- The only node of a childless value is itself. -/
theorem _root_.BorrowCheck.LLBCA.Read.of_childless {v u : Value} {S : PathElems}
    (hleaf : ∀ e, v.childAt e = none)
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
    (hvw : Env.VariantsWf D Δ Ω ∨ nv.toBC = n.toBC)
    (hr : Read root P n) (hw : Write root P nv root')
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular nv.toBC n.toBC)
    (hleaf : ∀ e, nv.childAt e = none) (hnc : ¬ nv.IsContentContainer)
    (hhard : (∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ nv.hardInitLfts, a ∈ F) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ∃ a ∈ n.hardInitLfts, a ∈ F) :
    Env.RevealPayload D Δ G F (Ω.update i root') :=
  h.write_within hl hvw hr hw hsub
    (fun _ _ hS _ hct => absurd ((Read.of_childless hleaf hS) ▸ hct) hnc)
    fun _ _ hS _ => (Read.of_childless hleaf hS) ▸ hhard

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
    (h : Env.RevealPayload D Δ G F Ω) (hvw : Env.VariantsWf D Δ Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α nv.toBC n.toBC)
    (hnc : ∀ S u, Read nv S u → nv.ForgetFreeAlong S → u.IsContentContainer →
      ∀ x root, Ω.lookup π.pos = some root → (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
        ¬ root.VisibleAlong π.projs)
    (hhard : ∀ S u, Read nv S u → nv.ForgetFreeAlong S →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u.hardInitLfts, a ∈ F) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ∃ a ∈ n.hardInitLfts, a ∈ F) :
    Env.RevealPayload D Δ G F Ω' :=
  Env.RevealPayload.envWrite hr hw fun _ _ hl hrd hwr => h.write_within hl (.inl hvw) hrd hwr hsub
    (fun S u hS hf hct x hm => hnc S u hS hf hct x _ hl hm) hhard

/-- `Env.RevealPayload.envWrite_within` for a written leaf with no hard initial lifetime. -/
theorem Env.RevealPayload.envWrite_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (h : Env.RevealPayload D Δ G F Ω) (hvw : Env.VariantsWf D Δ Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α nv.toBC n.toBC)
    (hleaf : ∀ e, nv.childAt e = none) (hnc : ¬ nv.IsContentContainer)
    (hhard : nv.hardInitLfts = ∅) :
    Env.RevealPayload D Δ G F Ω' :=
  Env.RevealPayload.envWrite hr hw fun _ _ hl hrd hwr =>
    h.write_leaf hl (.inl hvw) hrd hwr hsub hleaf hnc fun _ ⟨a, ha, _⟩ => by simp [hhard] at ha

/-- `Env.RevealPayload.envWrite_within` for a written leaf keeping the hard initial lifetimes of
    the replaced node, no mutable borrow. -/
theorem Env.RevealPayload.envWrite_leaf_same {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (h : Env.RevealPayload D Δ G F Ω) (hvw : Env.VariantsWf D Δ Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α nv.toBC n.toBC)
    (hleaf : ∀ e, nv.childAt e = none) (hnc : ¬ nv.IsContentContainer)
    (hhard : nv.hardInitLfts ⊆ n.hardInitLfts)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.RevealPayload D Δ G F Ω' :=
  Env.RevealPayload.envWrite hr hw fun _ _ hl hrd hwr =>
    h.write_leaf hl (.inl hvw) hrd hwr hsub hleaf hnc fun _ ⟨a, ha, haF⟩ => ⟨hmb, a, hhard ha, haF⟩

/-- Every node of `v` has its hard initial lifetimes in `K` and is no typed container. -/
def _root_.BorrowCheck.LLBCA.Value.HardIn (K : Finset Lifetime) (v : Value) : Prop :=
  ∀ S u, Read v S u → u.hardInitLfts ⊆ K ∧ ¬ u.IsContentContainer

theorem _root_.BorrowCheck.LLBCA.Value.HardIn.of_children {K : Finset Lifetime} {v : Value}
    (hv : v.hardInitLfts ⊆ K)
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

theorem _root_.BorrowCheck.LLBCA.Value.HardIn.of_leaf {K : Finset Lifetime} {v : Value}
    (hv : v.hardInitLfts ⊆ K)
    (hnc : ¬ v.IsContentContainer) (hl : ∀ e, v.childAt e = none) : v.HardIn K :=
  .of_children hv hnc fun e c hc => by rw [hl] at hc; cases hc

/-- `Env.RevealPayload.envWrite_within` for a written value whose nodes have their hard initial
    lifetimes among those of the replaced node, no mutable borrow. -/
theorem Env.RevealPayload.envWrite_hardIn {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (h : Env.RevealPayload D Δ G F Ω) (hvw : Env.VariantsWf D Δ Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α nv.toBC n.toBC) (hin : nv.HardIn n.hardInitLfts)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.RevealPayload D Δ G F Ω' :=
  h.envWrite_within hvw hr hw hsub (fun S u hS _ hct => absurd hct (hin S u hS).2)
    fun S u hS _ _ ⟨a, ha, haF⟩ => ⟨hmb, a, (hin S u hS).1 ha, haF⟩

/-- Every node of `v` has its hard initial lifetimes in `K`. -/
def _root_.BorrowCheck.LLBCA.Value.HardAll (K : Finset Lifetime) (v : Value) : Prop :=
  ∀ S u, Read v S u → u.hardInitLfts ⊆ K

theorem _root_.BorrowCheck.LLBCA.Value.HardAll.of_children {K : Finset Lifetime} {v : Value}
    (hv : v.hardInitLfts ⊆ K) (hc : ∀ e c, v.childAt e = some c → c.HardAll K) :
    v.HardAll K := by
  intro S u hS
  cases S with
  | nil =>
      obtain rfl : u = v := Read.det hS (.base rfl rfl)
      exact hv
  | cons e S =>
      obtain ⟨c, hce, hcu⟩ := Read.cons_iff.mp hS
      exact hc e c hce S u hcu

/-- `Env.RevealPayload.envWrite_hardIn` for a written value that may contain typed containers,
    written at a path BC does not see in the frames below the current one. -/
theorem Env.RevealPayload.envWrite_hardAll {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (h : Env.RevealPayload D Δ G F Ω) (hvw : Env.VariantsWf D Δ Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α nv.toBC n.toBC) (hin : nv.HardAll n.hardInitLfts)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hP : ∀ x root, Ω.lookup π.pos = some root →
      (BC.Binder.named x, root) ∈ Ω.outFrames.bindings → ¬ root.VisibleAlong π.projs) :
    Env.RevealPayload D Δ G F Ω' :=
  h.envWrite_within hvw hr hw hsub (fun _ _ _ _ _ x root hl hm => hP x root hl hm)
    fun S u hS _ _ ⟨a, ha, haF⟩ => ⟨hmb, a, hin S u hS ha, haF⟩

/-- The subtyping of a written node against the replaced one, its nodes fixed by the read and the
    write. -/
theorem EnvWrite.subtype_at {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {G : BC.LftCtx}
    {Ω Ω₁ : Env} {π : Path} {n nv : Value} (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω₁)
    (h : EnvRead Ω π n → EnvWrite Ω π nv Ω₁ → ∀ Α, BC.Subtype D Δ G Α nv.toBC n.toBC) :
    ∀ Α, BC.Subtype D Δ G Α nv.toBC n.toBC :=
  h hr hw

/-- The loan side of ReorgEnd-ReservedBorrow-Activate keeps the hard initial lifetimes of the
    reserved loan. -/
theorem Value.resActivate_loan_hardAll {res_l vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value} :
    (if res_l then
        Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).HardAll
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts := by
  have hK : β₀ ∈ (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts := by
    cases res_l with | false | true => simp [Value.hardInitLfts]
  have hml : ∀ b β, (Value.mutLoan b ℓ β₀ β τ_f_l τ_s_l).HardAll
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts :=
    fun _ _ => .of_children (by simpa [Value.hardInitLfts] using hK)
      fun e c hc => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  have hfml : ∀ {K v}, Value.HardAll K v → (Value.fakeMutLoan none v).HardAll K :=
    fun hv => .of_children (by simp [Value.hardInitLfts])
      fun e c hc => by
        cases e with
        | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hv
        | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  have harl : ∀ {K v}, Value.HardAll K v → (Value.activatedResLoan α_l τ_p_l v_c.toBC β_l
      (latestFuture τ_f_l τ_s_l) v).HardAll K :=
    fun hv => .of_children (by simp [Value.hardInitLfts])
      fun e c hc => by
        cases e with
        | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hv
        | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  have hinner : (if vis && β_l.isNone then
      Value.fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l).HardAll
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts := by
    split
    · exact hfml (hml _ _)
    · exact hml _ _
  split
  · exact harl hinner
  · exact hinner

/-- Every node of `v` along a path crossing no forgettability source has its hard initial
    lifetimes in `K`. -/
def _root_.BorrowCheck.LLBCA.Value.HardInFree (K : Finset Lifetime) (v : Value) : Prop :=
  ∀ S u, Read v S u → v.ForgetFreeAlong S → u.hardInitLfts ⊆ K

theorem _root_.BorrowCheck.LLBCA.Value.HardInFree.of_children {K : Finset Lifetime} {v : Value}
    (hv : v.hardInitLfts ⊆ K)
    (hc : ∀ e c, v.childAt e = some c → v.forgetSourceAt e = none → c.HardInFree K) :
    v.HardInFree K := by
  intro S u hS hfS
  cases S with
  | nil =>
      obtain rfl : u = v := Read.det hS (.base rfl rfl)
      exact hv
  | cons e S =>
      obtain ⟨c, hce, hcu⟩ := Read.cons_iff.mp hS
      exact hc e c hce hfS.1 S u hcu (hfS.2 c hce)

/-- The loan side of ReorgEnd-ReservedBorrow-Cyclic keeps, along forget-free paths, the hard
    initial lifetimes of the reserved loan (the cyclic reserved loan is a forgettability source). -/
theorem Value.resCyclic_loan_hardInFree {res_l vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ β₀ : Lifetime} {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty}
    {τ_s_l : List BC.Ty} {v_c v'_c : Value} :
    (if res_l then
        Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l
            v'_c)).HardInFree
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts := by
  have hK : β₀ ∈ (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts := by
    cases res_l with | false | true => simp [Value.hardInitLfts]
  have hcrl : ∀ b β, (Value.cyclicResLoan b ℓ Α_c β₀ β τ_f_l τ_s_l v'_c).HardInFree
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts :=
    fun _ _ => .of_children (by simpa [Value.hardInitLfts] using hK)
      fun e c hc hfs => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt, Value.forgetSourceAt] at hc hfs
  have hfml : ∀ {K v}, Value.HardInFree K v → (Value.fakeMutLoan none v).HardInFree K :=
    fun hv => .of_children (by simp [Value.hardInitLfts])
      fun e c hc _ => by
        cases e with
        | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hv
        | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  have harl : ∀ {K v}, Value.HardInFree K v → (Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l
      (latestFuture τ_f_l τ_s_l) v).HardInFree K :=
    fun hv => .of_children (by simp [Value.hardInitLfts])
      fun e c hc _ => by
        cases e with
        | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hv
        | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  have hinner : (if vis && β_l.isNone then
      Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
        τ_s_l v'_c)
      else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c).HardInFree
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts := by
    split
    · exact hfml (hcrl _ _)
    · exact hcrl _ _
  split
  · exact harl hinner
  · exact hinner

/-- Proof-only: the tracked nodes at or below the projections of `π` in the frames below the
    current one, at every depth, in the state `Ω'` a step from `Ω` reaches, for the tracked sets
    of the carry from `Ω` (the counterpart of `Env.KillCarryBelow`). -/
def Env.RevealCarryBelow (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Nat → Finset Lifetime) (Ξ : BC.LftCtx)
    (Ω Ω' : Env) (π : Path) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k →
    Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω) →
    ∀ π' : Path, π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      ∀ root', (Env.outFrames^[k] Ω').lookup π'.pos = some root' →
        Env.RevealPayloadAt D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω') root'
          π'.projs

/-- **The carry across a write keeping the hidden lifetimes**, given the step on the frames at
    the depth of the write, in the context of the source. -/
theorem Env.RevealCarry.of_write {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} {π : Path} {old new : Value} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω')
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ.thaw Ω'))
    (hstep : ∀ (k : Nat) (F : Finset Lifetime) (π' : Path), F ⊆ L k →
      π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      EnvRead (Env.outFrames^[k] Ω) π' old →
      EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω) →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω')) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F hF hk
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact hk.mono hle (Finset.Subset.refl _)
  · exact (hstep k F π' hF hp hq hr' hw' hk).mono hle (Finset.Subset.refl _)

/-- `Env.RevealCarry.of_write` with the well-formedness of the sets of variants of the frames at
    the depth of the write, from that of the source. -/
theorem Env.RevealCarry.of_writeV {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} {π : Path} {old new : Value} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω')
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ.thaw Ω')) (hvw : Env.VariantsWf D Δ Ω)
    (hstep : ∀ (k : Nat) (F : Finset Lifetime) (π' : Path), F ⊆ L k →
      π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      EnvRead (Env.outFrames^[k] Ω) π' old →
      EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') →
      Env.VariantsWf D Δ (Env.outFrames^[k] Ω) →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω) →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω')) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw hle fun k F π' hF hp hq hr' hw' =>
    hstep k F π' hF hp hq hr' hw' (Env.VariantsWf.iterate_outFrames hvw k)

/-- The payload across a write whose tracked nodes at or below the written path are covered. -/
theorem Env.RevealPayload.envWrite_below {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (h : Env.RevealPayload D Δ G F Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α nv.toBC n.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hin : ∀ root', Ω'.lookup π.pos = some root' →
      Env.RevealPayloadAt D Δ G F Ω' root' π.projs) :
    Env.RevealPayload D Δ G F Ω' := by
  obtain ⟨hl₀, hwr₀, hΩ₀⟩ := hw
  refine Env.RevealPayload.envWrite hr ⟨hl₀, hwr₀, hΩ₀⟩ fun root root' hl hrd hwr => ?_
  have hroot := Option.some.inj (hl₀.symm.trans hl)
  subst hroot
  obtain rfl := Write.det hwr₀ hwr
  subst hΩ₀
  exact h.write hl (.inl hvw) hrd hwr hsub
    fun x Q₀ e R y' c' u' hmem _ hvis hy' hct hyc hu hfree hmb hob hPZ =>
      .inl (hin _ (Env.lookup_update_self hl) x Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree
        hmb hob hPZ)

/-- **The carry across a step made of one lowering write**, given the tracked nodes below it. -/
theorem Env.RevealCarry.one_write {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ.thaw Ω'))
    (hin : Env.RevealCarryBelow D Δ L Ξ Ω Ω' π) (hvw : Env.VariantsWf D Δ Ω) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw hle fun k F π' hF hp hq hr' hw' h =>
    h.envWrite_below hr' hw' hsub (Env.VariantsWf.iterate_outFrames hvw k) fun root' hl => hin k F hF h π' hp hq root' hl

/-- **The carry across a step made of two lowering writes**, the first one keeping the carried
    covers (`hstep₀`), given the tracked nodes below the second one. -/
theorem Env.RevealCarry.two_writes {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω₁ Ω' : Env} {π₀ π₁ : Path} {old₀ new₀ old₁ new₁ : Value}
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hstep₀ : ∀ (F : Finset Lifetime) (E E' : Env) (π' : Path), EnvRead E π' old₀ →
      EnvWrite E π' new₀ E' → Env.VariantsWf D Δ E → Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F E →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F E')
    (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω')
    (hsub₁ : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new₁.toBC old₁.toBC)
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ.thaw Ω'))
    (hin : Env.RevealCarryBelow D Δ L Ξ Ω Ω' π₁)
    (hvw : Env.VariantsWf D Δ Ω) (hvn₀ : new₀.VariantsWf D Δ.toBC) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F hF hk
  have h₁ : Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω₁) := by
    rcases EnvWrite.iterate_outFrames_offset hr₀ hw₀ k with heq | ⟨π', -, -, hr', hw'⟩
    · rw [heq]
      exact hk
    · exact hstep₀ F _ _ π' hr' hw' (Env.VariantsWf.iterate_outFrames hvw k) hk
  refine Env.RevealPayload.mono ?_ hle (Finset.Subset.refl _)
  rcases EnvWrite.iterate_outFrames_offset hr₁ hw₁ k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact h₁
  · refine h₁.envWrite_below hr' hw' hsub₁
      (Env.VariantsWf.iterate_outFrames (hw₀.variantsWf hvw hvn₀) k) fun root' hl => hin k F hF hk π' ?_ hq root' hl
    rw [← EnvWrite.outOffset_eq hw₀ k]
    exact hp

/-- **The carry across a step made of two writes**, each given on the frames at its depth. -/
theorem Env.RevealCarry.two_writes_step {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω₁ Ω' : Env} {π₀ π₁ : Path} {old₀ new₀ old₁ new₁ : Value}
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hstep₀ : ∀ (k : Nat) (F : Finset Lifetime) (π' : Path), π'.projs = π₀.projs →
      EnvRead (Env.outFrames^[k] Ω) π' old₀ →
      EnvWrite (Env.outFrames^[k] Ω) π' new₀ (Env.outFrames^[k] Ω₁) →
      Env.VariantsWf D Δ (Env.outFrames^[k] Ω) →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω) →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω₁))
    (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω')
    (hstep₁ : ∀ (k : Nat) (F : Finset Lifetime) (π' : Path), π'.projs = π₁.projs →
      EnvRead (Env.outFrames^[k] Ω₁) π' old₁ →
      EnvWrite (Env.outFrames^[k] Ω₁) π' new₁ (Env.outFrames^[k] Ω') →
      Env.VariantsWf D Δ (Env.outFrames^[k] Ω₁) →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω₁) →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω'))
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ.thaw Ω'))
    (hvw : Env.VariantsWf D Δ Ω) (hvn₀ : new₀.VariantsWf D Δ.toBC) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F _ hk
  have h₁ : Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω₁) := by
    rcases EnvWrite.iterate_outFrames_offset hr₀ hw₀ k with heq | ⟨π', -, hq, hr', hw'⟩
    · rw [heq]
      exact hk
    · exact hstep₀ k F π' hq hr' hw' (Env.VariantsWf.iterate_outFrames hvw k) hk
  refine Env.RevealPayload.mono ?_ hle (Finset.Subset.refl _)
  rcases EnvWrite.iterate_outFrames_offset hr₁ hw₁ k with heq | ⟨π', -, hq, hr', hw'⟩
  · rw [heq]
    exact h₁
  · exact hstep₁ k F π' hq hr' hw'
      (Env.VariantsWf.iterate_outFrames (hw₀.variantsWf hvw hvn₀) k) h₁

/-- The named outer bindings of the frames below a deeper frame are named outer bindings. -/
theorem Env.mem_outFrames_of_iterate {Ω : Env} (k : Nat) {x : String} {r : Value}
    (h : (BC.Binder.named x, r) ∈ (Env.outFrames^[k] Ω).outFrames.bindings) :
    (BC.Binder.named x, r) ∈ Ω.outFrames.bindings := by
  rw [← Function.iterate_succ_apply' Env.outFrames, Function.iterate_succ_apply] at h
  exact Env.mem_bindings_of_mem_iterate_outFrames k h

end BorrowCheck.LLBCA.Call

end
