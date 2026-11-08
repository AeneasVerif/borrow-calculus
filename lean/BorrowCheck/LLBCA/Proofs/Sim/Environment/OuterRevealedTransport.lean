module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Transporting `outer_revealed_covered` along a node relation

A step that rewrites the outer frames node by node (a checked refinement, a pin) keeps
`outer_revealed_covered` when the rewriting keeps the children, the visible children, the
forgettability sources, the typed containers at visible paths, the hard initial lifetimes, and
the BC views inside the typed containers. -/

section
variable {Rel : Value → Value → Prop}

theorem Value.rel_read_back
    (hchild : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' → v'.childAt e = some c' →
      ∃ c, v.childAt e = some c ∧ Rel c c') :
    ∀ {P : PathElems} {v v' s : Value}, Rel v v' → Read v' P s → ∃ r, Read v P r ∧ Rel r s
  | [], v, v', s, h, hs => by
      obtain rfl : s = v' := Read.det hs (.base rfl rfl)
      exact ⟨v, .base rfl rfl, h⟩
  | e :: P, v, v', s, h, hs => by
      obtain ⟨c', hc', hcs⟩ := Read.cons_iff.mp hs
      obtain ⟨c, hc, hcr⟩ := hchild h hc'
      obtain ⟨r, hr, hrr⟩ := Value.rel_read_back hchild hcr hcs
      exact ⟨r, Read.cons_iff.mpr ⟨c, hc, hr⟩, hrr⟩

theorem Value.rel_read_fwd
    (hchild' : ∀ {v v' : Value} {e : PathElem} {c : Value}, Rel v v' → v.childAt e = some c →
      ∃ c', v'.childAt e = some c' ∧ Rel c c') :
    ∀ {P : PathElems} {v v' r : Value}, Rel v v' → Read v P r → ∃ s, Read v' P s ∧ Rel r s
  | [], v, v', r, h, hr => by
      obtain rfl : r = v := Read.det hr (.base rfl rfl)
      exact ⟨v', .base rfl rfl, h⟩
  | e :: P, v, v', r, h, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      obtain ⟨c', hc', hcc⟩ := hchild' h hc
      obtain ⟨s, hs, hrs⟩ := Value.rel_read_fwd hchild' hcc hcr
      exact ⟨s, Read.cons_iff.mpr ⟨c', hc', hs⟩, hrs⟩

theorem Value.rel_visibleAlong_back
    (hchild : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' → v'.childAt e = some c' →
      ∃ c, v.childAt e = some c ∧ Rel c c')
    (hvc : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.visibleChildAt e = some c' → ∃ c, v.visibleChildAt e = some c) :
    ∀ {P : PathElems} {v v' : Value}, Rel v v' → v'.VisibleAlong P → v.VisibleAlong P
  | [], v, _, _, _ => Value.visibleAlong_nil v
  | e :: P, v, v', h, hv => by
      obtain ⟨c', hc', hcv⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c, hc⟩ := hvc h hc'
      obtain ⟨c₀, hc₀, hcr⟩ := hchild h (Value.childAt_of_visibleChildAt hc')
      obtain rfl : c = c₀ :=
        Option.some.inj ((Value.childAt_of_visibleChildAt hc).symm.trans hc₀)
      exact Value.visibleAlong_cons.mpr ⟨c, hc, Value.rel_visibleAlong_back hchild hvc hcr hcv⟩

theorem Value.rel_forgetFreeAlong_back
    (hchild' : ∀ {v v' : Value} {e : PathElem} {c : Value}, Rel v v' → v.childAt e = some c →
      ∃ c', v'.childAt e = some c' ∧ Rel c c')
    (hfs : ∀ {v v' : Value} {e : PathElem}, Rel v v' → v'.forgetSourceAt e = none →
      v.forgetSourceAt e = none) :
    ∀ {P : PathElems} {v v' : Value}, Rel v v' → v'.ForgetFreeAlong P → v.ForgetFreeAlong P
  | [], _, _, _, _ => trivial
  | e :: P, v, v', h, hf => by
      refine ⟨hfs h hf.1, fun c hc => ?_⟩
      obtain ⟨c', hc', hcc⟩ := hchild' h hc
      exact Value.rel_forgetFreeAlong_back hchild' hfs hcc (hf.2 c' hc')

/-- **`outer_revealed_covered` along a node relation.** `Rel` relates every named outer root of
    the target to one of the source; it keeps the children both ways, the visible children,
    the forgettability sources, the hard initial lifetimes, and does not turn a mutable borrow
    into a node with hard lifetimes. At a visible path, a typed container of the target comes
    from one of the source (`hcont`) whose covers keep their BC view (`hcov`).
    Here `hW` transports the
    `Env.wfCtx` of the source to the target. -/
theorem Env.OuterRevealedCovered.of_rel_wfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hW : Env.wfCtx Γ Ω' = Env.wfCtx Γ Ω)
    (hchild : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' → v'.childAt e = some c' →
      ∃ c, v.childAt e = some c ∧ Rel c c')
    (hchild' : ∀ {v v' : Value} {e : PathElem} {c : Value}, Rel v v' → v.childAt e = some c →
      ∃ c', v'.childAt e = some c' ∧ Rel c c')
    (hvc : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.visibleChildAt e = some c' → ∃ c, v.visibleChildAt e = some c)
    (hfs : ∀ {v v' : Value} {e : PathElem}, Rel v v' → v'.forgetSourceAt e = none →
      v.forgetSourceAt e = none)
    (hhard : ∀ {v v' : Value}, Rel v v' → v'.hardInitLfts ⊆ v.hardInitLfts)
    (hmb : ∀ {v v' : Value}, Rel v v' → ∀ ℓ α₀ α τ_p_0 τ_p w,
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → v'.hardInitLfts = ∅)
    (hroots : ∀ x r', (BC.Binder.named x, r') ∈ Ω'.outFrames.bindings →
      ∃ r, (BC.Binder.named x, r) ∈ Ω.outFrames.bindings ∧ Rel r r' ∧
        (∀ Q₀ y y', r'.VisibleAlong Q₀ → Read r Q₀ y → Read r' Q₀ y' → Rel y y' →
          y'.IsContentContainer → y.IsContentContainer ∧
            ∀ e c c', y.childAt e = some c → y'.childAt e = some c' → Rel c c' →
              ∀ R w, Read c R w → ∃ w', Read c' R w' ∧ w'.toBC = w.toBC)) :
    Env.OuterRevealedCovered D Δ Γ Ω' := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct' hyc' hu' hfree hmb' ⟨a, ha, hfz, hh⟩
  obtain ⟨r, hmem₀, hrel, hcon⟩ := hroots x r' hmem
  obtain ⟨y, hy, hyrel⟩ := Value.rel_read_back hchild hrel hy'
  obtain ⟨hct, hcov⟩ := hcon Q₀ y y' hvis hy hy' hyrel hct'
  obtain ⟨c, hyc, hcrel⟩ := hchild hyrel hyc'
  obtain ⟨u, hu, hurel⟩ := Value.rel_read_back hchild hcrel hu'
  have hfree₀ := Value.rel_forgetFreeAlong_back hchild' hfs hrel hfree
  have hmbu : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w hu'
    rw [hmb hurel ℓ α₀ α τ_p_0 τ_p w hu'] at ha
    simp at ha
  obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h x r Q₀ e R y c u hmem₀
    (Value.rel_visibleAlong_back hchild hvc hrel hvis) hy hct hyc hu hfree₀ hmbu
    ⟨a, hhard hurel ha, hfz, fun h' => hh ((hhid a).mpr h')⟩
  obtain ⟨w', hw', hwe⟩ := hcov e c c' hyc hyc' hcrel R₁ w hw
  refine ⟨R₁, R₂, w', hR, hw', Α, inside, ?_⟩
  rw [hwe, hW]
  exact hf


/-- `Env.OuterRevealedCovered.of_rel_wfCtx` from the hidden lifetimes alone. Read off the
    body `Γ ∪ {hidden(Ω), ∅}` (`Env.wfCtx_congr_hidden`). -/
theorem Env.OuterRevealedCovered.of_rel {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hchild : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' → v'.childAt e = some c' →
      ∃ c, v.childAt e = some c ∧ Rel c c')
    (hchild' : ∀ {v v' : Value} {e : PathElem} {c : Value}, Rel v v' → v.childAt e = some c →
      ∃ c', v'.childAt e = some c' ∧ Rel c c')
    (hvc : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.visibleChildAt e = some c' → ∃ c, v.visibleChildAt e = some c)
    (hfs : ∀ {v v' : Value} {e : PathElem}, Rel v v' → v'.forgetSourceAt e = none →
      v.forgetSourceAt e = none)
    (hhard : ∀ {v v' : Value}, Rel v v' → v'.hardInitLfts ⊆ v.hardInitLfts)
    (hmb : ∀ {v v' : Value}, Rel v v' → ∀ ℓ α₀ α τ_p_0 τ_p w,
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → v'.hardInitLfts = ∅)
    (hroots : ∀ x r', (BC.Binder.named x, r') ∈ Ω'.outFrames.bindings →
      ∃ r, (BC.Binder.named x, r) ∈ Ω.outFrames.bindings ∧ Rel r r' ∧
        (∀ Q₀ y y', r'.VisibleAlong Q₀ → Read r Q₀ y → Read r' Q₀ y' → Rel y y' →
          y'.IsContentContainer → y.IsContentContainer ∧
            ∀ e c c', y.childAt e = some c → y'.childAt e = some c' → Rel c c' →
              ∀ R w, Read c R w → ∃ w', Read c' R w' ∧ w'.toBC = w.toBC)) :
    Env.OuterRevealedCovered D Δ Γ Ω' :=
  Env.OuterRevealedCovered.of_rel_wfCtx h
    hhid (Env.wfCtx_congr_hidden Γ hhid) hchild hchild' hvc hfs hhard hmb hroots

theorem Value.VisibleAlong.of_append {v : Value} {P S : PathElems} (h : v.VisibleAlong (P ++ S)) :
    v.VisibleAlong P := by
  induction P generalizing v with
  | nil => exact Value.visibleAlong_nil v
  | cons e P ih =>
      obtain ⟨c, hc, hcP⟩ := Value.visibleAlong_cons.mp h
      exact Value.visibleAlong_cons.mpr ⟨c, hc, ih hcP⟩

/-- A write strictly below a node keeps its hard initial lifetimes. -/
theorem Write.hardInitLfts_cons {y nv x : Value} {e : PathElem} {S : PathElems}
    (h : Write y (e :: S) nv x) : x.hardInitLfts = y.hardInitLfts := by
  cases h with
  | base hP _ => cases hP
  | _ => simp_all [Value.hardInitLfts]

/-- A write strictly below a node keeps it a typed container or not. -/
theorem Write.isContentContainer_cons {y nv x : Value} {e : PathElem} {S : PathElems}
    (h : Write y (e :: S) nv x) : x.IsContentContainer ↔ y.IsContentContainer := by
  cases h with
  | base hP _ => cases hP
  | @fieldAdt _ _ _ _ _ _ _ cons =>
      subst_vars
      cases cons with | _ => simp only [Value.IsContentContainer]
  | _ => simp_all [Value.IsContentContainer]

/-- A write strictly below a node keeps its forgettability sources. -/
theorem Write.forgetSourceAt_none_cons {y nv x : Value} {e : PathElem} {S : PathElems}
    (h : Write y (e :: S) nv x) (e' : PathElem) :
    x.forgetSourceAt e' = none ↔ y.forgetSourceAt e' = none := by
  cases h with
  | base hP _ => cases hP
  | @resLoan _ _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ hv _ hout _ =>
      subst hv hout
      cases res with | _ => cases e' with | _ => simp [Value.forgetSourceAt]
  | _ => subst_vars; cases e' with | _ => simp [Value.forgetSourceAt]

/-- A write strictly below a mutable borrow leaves a mutable borrow. -/
theorem Write.mutBorrow_cons {y nv x : Value} {e : PathElem} {S : PathElems}
    (h : Write y (e :: S) nv x) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {w : Value} (hy : y = .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    ∃ w', x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w' := by
  subst hy
  cases h with
  | base hP _ => cases hP
  | derefMutBorrow hv _ hout _ =>
      cases hv
      exact ⟨_, hout⟩
  | _ => simp_all

/-- Reading back through a write of a node `nv` with the children of the replaced node `n`: a
    node of the target is the node of the source at the same path, or `nv` itself, or the image
    of a strict ancestor of the written position. -/
theorem Write.read_back_swap {v v' n nv x' : Value} {P Z : PathElems}
    (hw : Write v P nv v') (hr : Read v P n) (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hx : Read v' Z x') :
    ∃ x, Read v Z x ∧ (x' = x ∨ (Z = P ∧ x' = nv) ∨
      ∃ T, T ≠ [] ∧ P = Z ++ T ∧ Write x T nv x') := by
  rcases hw.read_cases hx with ⟨_, hs⟩ | ⟨S, hZ, hn⟩ | ⟨S, hP, hS, old, hold, hwo⟩
  · exact ⟨x', hs, .inl rfl⟩
  · subst hZ
    cases S with
    | nil =>
        obtain rfl : x' = nv := Read.det hn (.base rfl rfl)
        exact ⟨n, by simpa using hr, .inr (.inl ⟨by simp, rfl⟩)⟩
    | cons e S =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hn
        rw [hchild] at hc
        exact ⟨x', hr.append (Read.cons_iff.mpr ⟨c, hc, hcS⟩), .inl rfl⟩
  · exact ⟨old, hold, .inr (.inr ⟨S, hS, hP, hwo⟩)⟩

/-- Forward through a write of a node `nv` with the children and the BC view of the replaced
    node `n`, a node of the source has an image at the same path with the same BC view. -/
theorem Write.read_fwd_swap {v v' n nv w : Value} {P R : PathElems}
    (hw : Write v P nv v') (hr : Read v P n) (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hto : nv.toBC = n.toBC) (hrw : Read v R w) :
    ∃ w', Read v' R w' ∧ w'.toBC = w.toBC := by
  by_cases hPR : P <+: R
  · obtain ⟨T, rfl⟩ := hPR
    obtain ⟨m, hm, hmT⟩ := hrw.split
    obtain rfl : m = n := Read.det hm hr
    cases T with
    | nil =>
        obtain rfl : w = m := Read.det hmT (.base rfl rfl)
        exact ⟨nv, by simpa using hw.readback, hto⟩
    | cons e T =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmT
        rw [← hchild] at hc
        exact ⟨w, hw.readback.append (Read.cons_iff.mpr ⟨c, hc, hcT⟩), rfl⟩
  · by_cases hRP : R <+: P
    · obtain ⟨T, rfl⟩ := hRP
      obtain ⟨v₁, v₁', hv₁, hwT, hwR⟩ := Write.split hw
      obtain rfl : v₁ = w := Read.det hv₁ hrw
      obtain ⟨m, hm, hmT⟩ := hr.split
      obtain rfl : m = v₁ := Read.det hm hv₁
      exact ⟨v₁', hwR.readback, hwT.toBC_congr hmT hto⟩
    · exact ⟨w, (Write.read_disjoint_value hw ⟨hPR, hRP⟩).mpr hrw, rfl⟩

/-- Back through a write of a node `nv` with the children of the replaced node `n` and no more
    forgettability sources, a path crossing no forgettability source crosses none in the
    source. -/
theorem Write.forgetFreeAlong_back_swap {n nv : Value}
    (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none) :
    ∀ {Z P : PathElems} {v v' : Value}, Write v P nv v' → Read v P n →
      v'.ForgetFreeAlong Z → v.ForgetFreeAlong Z
  | [], _, _, _, _, _, _ => trivial
  | e :: Z, P, v, v', hw, hr, ⟨hfs', hch'⟩ => by
      cases P with
      | nil =>
          obtain rfl : n = v := Read.det hr (.base rfl rfl)
          obtain rfl : nv = v' := Read.det hw.readback (.base rfl rfl)
          refine ⟨hfs e hfs', fun c hc => hch' c ?_⟩
          rw [hchild, hc]
      | cons e₁ P₁ =>
          refine ⟨(hw.forgetSourceAt_none_cons e).mp hfs', fun c hc => ?_⟩
          by_cases he : e = e₁
          · subst he
            obtain ⟨v₁, v₁', hv₁, hw₁, hwe⟩ := Write.split (π₀ := [e]) hw
            obtain rfl : v₁ = c := Read.det hv₁ (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
            obtain ⟨c₀, hc₀, hr₁⟩ := Read.cons_iff.mp hr
            obtain rfl : c₀ = v₁ := Option.some.inj (hc₀.symm.trans hc)
            obtain ⟨c', hc', hc'r⟩ := Read.cons_iff.mp hwe.readback
            obtain rfl : v₁' = c' := Read.det hc'r (.base rfl rfl)
            exact Write.forgetFreeAlong_back_swap hchild hfs hw₁ hr₁ (hch' _ hc')
          · have hd : PathElems.Disjoint (e₁ :: P₁) [e] := by
              simp [PathElems.Disjoint, List.cons_prefix_cons, Ne.symm he, he]
            have hr' := (Write.read_disjoint_value hw hd).mpr
              (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
            obtain ⟨c', hc', hc'r⟩ := Read.cons_iff.mp hr'
            obtain rfl : c' = c := Read.det (.base rfl rfl) hc'r
            exact hch' c' hc'

/-- Forward through a write of a node `nv` with the children of the replaced node `n`, a node of
    the source whose BC view satisfies `Q` has an image at the same path whose BC view satisfies
    `Q`, given that the writes at and below an ancestor-or-self of the written path carry `Q`
    (`hpre`). -/
theorem Write.read_fwd_swap_of {Q : BC.Value → Prop} {v v' n nv w : Value} {P R : PathElems}
    (hw : Write v P nv v') (hr : Read v P n) (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hpre : ∀ T x x', P = R ++ T → Read v R x → Write x T nv x' → Q x.toBC → Q x'.toBC)
    (hrw : Read v R w) (hq : Q w.toBC) :
    ∃ w', Read v' R w' ∧ Q w'.toBC := by
  by_cases hPR : P <+: R
  · obtain ⟨T, rfl⟩ := hPR
    obtain ⟨m, hm, hmT⟩ := hrw.split
    obtain rfl : m = n := Read.det hm hr
    cases T with
    | nil =>
        obtain rfl : w = m := Read.det hmT (.base rfl rfl)
        exact ⟨nv, by simpa using hw.readback,
          hpre [] w nv (by simp) (by simpa using hrw) (.base rfl rfl) hq⟩
    | cons e T =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmT
        rw [← hchild] at hc
        exact ⟨w, hw.readback.append (Read.cons_iff.mpr ⟨c, hc, hcT⟩), hq⟩
  · by_cases hRP : R <+: P
    · obtain ⟨T, rfl⟩ := hRP
      obtain ⟨v₁, v₁', hv₁, hwT, hwR⟩ := Write.split hw
      obtain rfl : v₁ = w := Read.det hv₁ hrw
      exact ⟨v₁', hwR.readback, hpre T v₁ v₁' rfl hv₁ hwT hq⟩
    · exact ⟨w, (Write.read_disjoint_value hw ⟨hPR, hRP⟩).mpr hrw, hq⟩

end

/-! ## Node swaps and node insertions -/

/-- **`outer_revealed_covered` across a node swap that carries the covers**: replacing, in a
    binding, a node `n` by a node `nv` with the same children, no more forgettability sources and
    no hard initial lifetime keeps `outer_revealed_covered`, when no typed container appears at
    or below the written path `P` at a visible path (`P` is not visible, or `nv` is a leaf that
    is not a typed container), and the writes at and below an ancestor-or-self of `P` keep the
    forgettability of its BC view (`hpre`). The typed containers above `P` keep their head.
    Here `hW` transports the
    `Env.wfCtx` of the source to the target. -/
theorem Env.OuterRevealedCovered.swap_of_wfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hP : ¬ root.VisibleAlong P ∨ (¬ nv.IsContentContainer ∧ ∀ e, nv.childAt e = none))
    (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none)
    (hhard : nv.hardInitLfts = ∅)
    (hpre : ∀ (R T : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool), P = R ++ T →
      Read root R x → Write x T nv x' →
      BC.Forgettable D Δ.toBC (Env.wfCtx Γ Ω) Α inside x.toBC →
      BC.Forgettable D Δ.toBC (Env.wfCtx Γ Ω) Α inside x'.toBC)
    (hhid : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden)
    (hW : Env.wfCtx Γ (Ω.update i root') = Env.wfCtx Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb ⟨a, ha, hfz, hh⟩
  have hh₀ : a ∉ Ω.hidden := fun h' => hh ((hhid a).mpr h')
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
      h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb ⟨a, ha, hfz, hh₀⟩
    refine ⟨R₁, R₂, w, hR, hw₁, Α, inside, ?_⟩
    rw [hW]
    exact hf
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hnotext : ¬ P <+: Q₀ := by
    rintro ⟨S, rfl⟩
    rcases hP with hP | ⟨hnc, hleaf⟩
    · refine hP ((Write.visibleAlong_iff hw P (fun e' S' he' => ?_)).mp hvis.of_append)
      have := congrArg List.length he'
      simp at this
    · obtain ⟨m, hm, hmS⟩ := hy'.split
      have hmn : m = nv := Read.det hm hw.readback
      subst hmn
      cases S with
      | nil => exact hnc ((Read.det hmS (.base rfl rfl)) ▸ hct)
      | cons e₁ S =>
          obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hmS
          rw [hleaf] at hd
          cases hd
  have hvis₀ : root.VisibleAlong Q₀ :=
    (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
  obtain ⟨y, hy, hyy⟩ := Write.read_back_swap hw hr hchild hy'
  have hct₀ : y.IsContentContainer := by
    rcases hyy with rfl | ⟨rfl, -⟩ | ⟨T, hT, -, hwT⟩
    · exact hct
    · exact absurd ⟨[], by simp⟩ hnotext
    · cases T with
      | nil => exact absurd rfl hT
      | cons e₁ T => exact (hwT.isContentContainer_cons).mp hct
  have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  obtain ⟨u, hu₀, huu⟩ := Write.read_back_swap hw hr hchild hZ
  obtain ⟨y₂, hy₂, hrest⟩ := hu₀.split
  have hy₂y : y₂ = y := Read.det hy₂ hy
  subst y₂
  obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
  have hfacts : a ∈ u.hardInitLfts ∧ ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    rcases huu with rfl | ⟨-, hun⟩ | ⟨T, hT, -, hwT⟩
    · exact ⟨ha, hmb⟩
    · rw [hun, hhard] at ha
      simp at ha
    · cases T with
      | nil => exact absurd rfl hT
      | cons e₁ T =>
          refine ⟨hwT.hardInitLfts_cons ▸ ha, fun ℓ α₀ α τ_p_0 τ_p w hu => ?_⟩
          obtain ⟨w', rfl⟩ := hwT.mutBorrow_cons hu
          exact hmb _ _ _ _ _ _ rfl
  have hfree₀ := Write.forgetFreeAlong_back_swap hchild hfs hw hr hfree
  obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y c u hmem₀ hvis₀ hy hct₀ hyc₀
    hcu hfree₀ hfacts.2 ⟨a, hfacts.1, hfz, hh₀⟩
  obtain ⟨w', hw', hf'⟩ := Write.read_fwd_swap_of
    (Q := BC.Forgettable D Δ.toBC (Γ.extend Ω.hidden []) Α inside) hw hr hchild
    (fun T x x' hT hx hwx => hpre _ T x x' Α inside hT hx hwx)
    (hy.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
  obtain ⟨y₃, hy₃, hrest'⟩ := hw'.split
  obtain rfl : y₃ = y' := Read.det hy₃ hy'
  obtain ⟨c₃, hc₃, hcw⟩ := Read.cons_iff.mp hrest'
  obtain rfl : c₃ = c' := Option.some.inj (hc₃.symm.trans hyc)
  refine ⟨R₁, R₂, w', hR, hcw, Α, inside, ?_⟩
  rw [hW]
  exact hf'

/-- `Env.OuterRevealedCovered.swap_of_wfCtx` from the hidden lifetimes alone. Read off the
    body `Γ ∪ {hidden(Ω), ∅}` (`Env.wfCtx_congr_hidden`). -/
theorem Env.OuterRevealedCovered.swap_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hP : ¬ root.VisibleAlong P ∨ (¬ nv.IsContentContainer ∧ ∀ e, nv.childAt e = none))
    (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none)
    (hhard : nv.hardInitLfts = ∅)
    (hpre : ∀ (R T : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool), P = R ++ T →
      Read root R x → Write x T nv x' →
      BC.Forgettable D Δ.toBC (Γ.extend Ω.hidden []) Α inside x.toBC →
      BC.Forgettable D Δ.toBC (Γ.extend Ω.hidden []) Α inside x'.toBC)
    (hhid : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i root') :=
  Env.OuterRevealedCovered.swap_of_wfCtx h hl hr hw hP hchild hfs hhard hpre
    hhid (Env.wfCtx_congr_hidden Γ hhid)

/-- **`outer_revealed_covered` across a node swap**: `Env.OuterRevealedCovered.swap_of` for a node
    `nv` with the BC view of `n`; the covers keep their BC views (`Write.toBC_congr`).
    Here `hW` transports the
    `Env.wfCtx` of the source to the target. -/
theorem Env.OuterRevealedCovered.swap_wfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hP : ¬ root.VisibleAlong P ∨ (¬ nv.IsContentContainer ∧ ∀ e, nv.childAt e = none))
    (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none)
    (hhard : nv.hardInitLfts = ∅) (hto : nv.toBC = n.toBC)
    (hhid : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden)
    (hW : Env.wfCtx Γ (Ω.update i root') = Env.wfCtx Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i root') :=
  h.swap_of_wfCtx hl hr hw hP hchild hfs hhard (fun R T x x' _ _ hT hx hwx hf => by
    subst hT
    obtain ⟨m, hm, hmT⟩ := hr.split
    obtain rfl : m = x := Read.det hm hx
    rw [hwx.toBC_congr hmT hto]
    exact hf) hhid hW

/-- `Env.OuterRevealedCovered.swap_wfCtx` from the hidden lifetimes alone. Read off the
    body `Γ ∪ {hidden(Ω), ∅}` (`Env.wfCtx_congr_hidden`). -/
theorem Env.OuterRevealedCovered.swap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hP : ¬ root.VisibleAlong P ∨ (¬ nv.IsContentContainer ∧ ∀ e, nv.childAt e = none))
    (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none)
    (hhard : nv.hardInitLfts = ∅) (hto : nv.toBC = n.toBC)
    (hhid : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i root') :=
  Env.OuterRevealedCovered.swap_wfCtx h hl hr hw hP hchild hfs hhard hto
    hhid (Env.wfCtx_congr_hidden Γ hhid)

theorem Value.visibleAlong_append_read {v w : Value} {A B : PathElems}
    (h : v.VisibleAlong (A ++ B)) (hr : Read v A w) : w.VisibleAlong B := by
  induction A generalizing v with
  | nil =>
      have hwv : w = v := Read.det hr (.base rfl rfl)
      subst hwv
      simpa using h
  | cons e A ih =>
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp h
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      have hcc : c' = c := Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      subst hcc
      exact ih hcv hr'

theorem Value.VisibleAlong.append {v w : Value} {A B : PathElems}
    (h : v.VisibleAlong A) (hr : Read v A w) (hw : w.VisibleAlong B) :
    v.VisibleAlong (A ++ B) := by
  induction A generalizing v with
  | nil =>
      have hwv : w = v := Read.det hr (.base rfl rfl)
      subst hwv
      simpa using hw
  | cons e A ih =>
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp h
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      have hcc : c' = c := Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      subst hcc
      exact Value.visibleAlong_cons.mpr ⟨c', hc, ih hcv hr'⟩

theorem Value.ForgetFreeAlong.of_append {v : Value} {A B : PathElems}
    (h : v.ForgetFreeAlong (A ++ B)) : v.ForgetFreeAlong A := by
  induction A generalizing v with
  | nil => trivial
  | cons e A ih => exact ⟨h.1, fun c hc => ih (h.2 c hc)⟩

theorem Value.forgetFreeAlong_append_read {v w : Value} {A B : PathElems}
    (h : v.ForgetFreeAlong (A ++ B)) (hr : Read v A w) : w.ForgetFreeAlong B := by
  induction A generalizing v with
  | nil =>
      have hwv : w = v := Read.det hr (.base rfl rfl)
      subst hwv
      simpa using h
  | cons e A ih =>
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      exact ih (h.2 c hc) hr'

theorem Value.ForgetFreeAlong.append {v : Value} {A B : PathElems}
    (h : v.ForgetFreeAlong A) (hall : ∀ w, Read v A w → w.ForgetFreeAlong B) :
    v.ForgetFreeAlong (A ++ B) := by
  induction A generalizing v with
  | nil => simpa using hall v (.base rfl rfl)
  | cons e A ih =>
      exact ⟨h.1, fun c hc => ih (h.2 c hc) (fun w hw => hall w (Read.cons_iff.mpr ⟨c, hc, hw⟩))⟩

/-- Back through a write, a path that does not strictly extend the written position crosses
    the same forgettability sources: the nodes above the written position keep their head. -/
theorem Write.forgetFreeAlong_back_above {nv : Value} :
    ∀ {Z P : PathElems} {v v' : Value}, Write v P nv v' → (∀ e S, Z ≠ P ++ e :: S) →
      v'.ForgetFreeAlong Z → v.ForgetFreeAlong Z
  | [], _, _, _, _, _, _ => trivial
  | e :: Z, P, v, v', hw, hZ, ⟨hfs', hch'⟩ => by
      cases P with
      | nil => exact absurd rfl (hZ e Z)
      | cons e₁ P₁ =>
          refine ⟨(hw.forgetSourceAt_none_cons e).mp hfs', fun c hc => ?_⟩
          by_cases he : e = e₁
          · subst he
            obtain ⟨v₁, v₁', hv₁, hw₁, hwe⟩ := Write.split (π₀ := [e]) hw
            obtain rfl : v₁ = c := Read.det hv₁ (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
            obtain ⟨c', hc', hc'r⟩ := Read.cons_iff.mp hwe.readback
            obtain rfl : v₁' = c' := Read.det hc'r (.base rfl rfl)
            exact Write.forgetFreeAlong_back_above hw₁
              (fun e' S h => hZ e' S (by rw [h]; rfl)) (hch' _ hc')
          · have hd : PathElems.Disjoint (e₁ :: P₁) [e] := by
              simp [PathElems.Disjoint, List.cons_prefix_cons, Ne.symm he, he]
            have hr' := (Write.read_disjoint_value hw hd).mpr
              (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
            obtain ⟨c', hc', hc'r⟩ := Read.cons_iff.mp hr'
            obtain rfl : c' = c := Read.det (.base rfl rfl) hc'r
            exact hch' c' hc'

/-- Reading back through the insertion of a node `k` whose only child, at `e₀`, is the replaced
    node `n`: a node of the target is `k`, or a node of the source below `n`, or the node of
    the source at the same path (possibly an ancestor of `k`, rewritten). -/
theorem Write.read_back_insert {v v' n k x' : Value} {P Z : PathElems} {e₀ : PathElem}
    (hw : Write v P k v') (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n)
    (hr : Read v P n) (hx : Read v' Z x') :
    (Z = P ∧ x' = k) ∨ (∃ T, Z = P ++ e₀ :: T ∧ Read v (P ++ T) x') ∨
      (¬ P <+: Z ∧ ∃ x, Read v Z x ∧ (x' = x ∨ ∃ T, T ≠ [] ∧ P = Z ++ T ∧ Write x T k x')) := by
  rcases hw.read_cases hx with ⟨hd, hs⟩ | ⟨S, hZ, hn⟩ | ⟨S, hP, hS, old, hold, hwo⟩
  · exact .inr (.inr ⟨hd.1, x', hs, .inl rfl⟩)
  · subst hZ
    cases S with
    | nil => exact .inl ⟨by simp, Read.det hn (.base rfl rfl)⟩
    | cons e S =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hn
        obtain ⟨he, hcn⟩ := hk e c hc
        subst he hcn
        exact .inr (.inl ⟨S, rfl, hr.append hcS⟩)
  · refine .inr (.inr ⟨fun hpre => hS ?_, old, hold, .inr ⟨S, hS, hP, hwo⟩⟩)
    have h1 := hpre.length_le
    rw [hP, List.length_append] at h1
    exact List.eq_nil_of_length_eq_zero (by omega)

/-- Forward through the insertion of a node `k` above the replaced node `n` (`k.childAt e₀ =
    some n`) with the BC view of `n`: a node at or below `n` moves below `k`; any other node
    keeps its path and its BC view. -/
theorem Write.read_fwd_insert {v v' n k w : Value} {P R : PathElems} {e₀ : PathElem}
    (hw : Write v P k v') (hr : Read v P n) (hk₀ : k.childAt e₀ = some n)
    (hto : k.toBC = n.toBC) (hrw : Read v R w) :
    (∃ T, R = P ++ T ∧ Read v' (P ++ e₀ :: T) w) ∨
      (¬ P <+: R ∧ ∃ w', Read v' R w' ∧ w'.toBC = w.toBC) := by
  by_cases hPR : P <+: R
  · obtain ⟨T, rfl⟩ := hPR
    obtain ⟨m, hm, hmT⟩ := hrw.split
    have hmn : m = n := Read.det hm hr
    subst hmn
    exact .inl ⟨T, rfl, hw.readback.append (Read.cons_iff.mpr ⟨m, hk₀, hmT⟩)⟩
  · refine .inr ⟨hPR, ?_⟩
    by_cases hRP : R <+: P
    · obtain ⟨T, rfl⟩ := hRP
      obtain ⟨v₁, v₁', hv₁, hwT, hwR⟩ := Write.split hw
      obtain rfl : v₁ = w := Read.det hv₁ hrw
      obtain ⟨m, hm, hmT⟩ := hr.split
      obtain rfl : m = v₁ := Read.det hm hv₁
      exact ⟨v₁', hwR.readback, hwT.toBC_congr hmT hto⟩
    · exact ⟨w, (Write.read_disjoint_value hw ⟨hPR, hRP⟩).mpr hrw, rfl⟩

theorem Write.visibleAlong_insert_back {v v' n k : Value} {P T : PathElems} {e₀ : PathElem}
    (hw : Write v P k v') (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n)
    (hr : Read v P n) (h : v'.VisibleAlong (P ++ e₀ :: T)) : v.VisibleAlong (P ++ T) := by
  have hP : v.VisibleAlong P := (Write.visibleAlong_iff hw P (fun e S he => by
    have := congrArg List.length he
    simp at this)).mp h.of_append
  obtain ⟨c, hc, hcT⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read h hw.readback)
  obtain ⟨-, rfl⟩ := hk e₀ c (Value.childAt_of_visibleChildAt hc)
  exact hP.append hr hcT

theorem Write.forgetFreeAlong_insert_back {v v' n k : Value} {P T : PathElems} {e₀ : PathElem}
    (hw : Write v P k v') (hk₀ : k.childAt e₀ = some n)
    (hr : Read v P n) (h : v'.ForgetFreeAlong (P ++ e₀ :: T)) : v.ForgetFreeAlong (P ++ T) := by
  have hP : v.ForgetFreeAlong P := Write.forgetFreeAlong_back_above hw (fun e S he => by
    have := congrArg List.length he
    simp at this) h.of_append
  have hn : n.ForgetFreeAlong T := (Value.forgetFreeAlong_append_read h hw.readback).2 n hk₀
  exact hP.append fun w hw' => (Read.det hw' hr) ▸ hn

/-- **`outer_revealed_covered` across the insertion of a transparent node**: inserting, above a
    node `n` of a binding, a node `k` whose only child is `n`, which is not a typed container, has
    no hard initial lifetime and the BC view of `n`, keeps `outer_revealed_covered`. A path through
    `k` is a path of the source with the step into `k` removed, and the covers keep their BC
    views (`Write.toBC_congr`). Here `hW` transports the
    `Env.wfCtx` of the source to the target. -/
theorem Env.OuterRevealedCovered.insert_wfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {root root' n k : Value} {P : PathElems} {e₀ : PathElem}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P k root')
    (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n) (hk₀ : k.childAt e₀ = some n)
    (hnc : ¬ k.IsContentContainer) (hhard : k.hardInitLfts = ∅) (hto : k.toBC = n.toBC)
    (hhid : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden)
    (hW : Env.wfCtx Γ (Ω.update i root') = Env.wfCtx Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb ⟨a, ha, hfz, hh⟩
  have hh₀ : a ∉ Ω.hidden := fun h' => hh ((hhid a).mpr h')
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
      h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb ⟨a, ha, hfz, hh₀⟩
    refine ⟨R₁, R₂, w, hR, hw₁, Α, inside, ?_⟩
    rw [hW]
    exact hf
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hcov : ∀ {R₁ R₂ : PathElems} {w : Value} {Α : BC.LftSet} {inside : Bool},
      R = R₁ ++ R₂ → Read c' R₁ w →
      BC.Forgettable D Δ.toBC (Env.wfCtx Γ Ω) Α inside w.toBC →
      ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧ ∃ Α inside,
        BC.Forgettable D Δ.toBC (Env.wfCtx Γ (Ω.update i root')) Α inside w.toBC :=
    fun {R₁ R₂ w Α inside} hR hw₁ hf => ⟨R₁, R₂, w, hR, hw₁, Α, inside, by
      rw [hW]
      exact hf⟩
  have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  by_cases hPQ : P <+: Q₀
  · obtain ⟨S, rfl⟩ := hPQ
    rcases Write.read_back_insert hw hk hr hy' with ⟨-, hyk⟩ | ⟨T, hST, hyT⟩ | ⟨hn, -⟩
    · exact absurd (hyk ▸ hct) hnc
    · have hS : S = e₀ :: T := List.append_cancel_left hST
      subst hS
      have hvis₀ := Write.visibleAlong_insert_back hw hk hr hvis
      have hfree₀ : root.ForgetFreeAlong (P ++ T ++ e :: R) := by
        have h₁ := Write.forgetFreeAlong_insert_back (T := T ++ e :: R) hw hk₀ hr
          (by simpa only [List.append_assoc, List.cons_append] using hfree)
        simpa only [List.append_assoc] using h₁
      obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
        h x root (P ++ T) e R y' c' u' hmem₀ hvis₀ hyT hct hyc hu hfree₀ hmb ⟨a, ha, hfz, hh₀⟩
      exact hcov hR hw₁ hf
    · exact absurd (List.prefix_append P S) hn
  · have hvis₀ : root.VisibleAlong Q₀ :=
      (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hPQ ⟨e' :: S, hS.symm⟩)).mp hvis
    rcases Write.read_back_insert hw hk hr hZ with ⟨-, huk⟩ | ⟨T, hZT, huT⟩ | ⟨hPZ, u, hu₀, huu⟩
    · rw [huk, hhard] at ha
      simp at ha
    · -- the path of `u'` enters `k`: `P = Q₀ ++ e :: S₁` and `R = S₁ ++ e₀ :: T`
      obtain ⟨S₁, hPS, hRS⟩ : ∃ S₁, P = Q₀ ++ e :: S₁ ∧ R = S₁ ++ e₀ :: T := by
        rcases List.append_eq_append_iff.mp hZT with ⟨a', hQ, hX⟩ | ⟨c'', hQ, -⟩
        · cases a' with
          | nil =>
              simp only [List.append_nil] at hQ
              exact absurd (hQ ▸ List.prefix_refl Q₀) hPQ
          | cons e' S₁ =>
              simp only [List.cons_append, List.cons.injEq] at hX
              obtain ⟨rfl, rfl⟩ := hX
              exact ⟨S₁, hQ, rfl⟩
        · exact absurd ⟨c'', hQ.symm⟩ hPQ
      subst hPS hRS
      obtain ⟨y, y₁', hy, hwy, hwQ⟩ := Write.split hw
      have hyy : y₁' = y' := Read.det hwQ.readback hy'
      subst hyy
      obtain ⟨c, c₁', hc, hwc, hwe⟩ := Write.split (π₀ := [e]) hwy
      obtain ⟨c₂, hc₂, hc₂r⟩ := Read.cons_iff.mp hwe.readback
      have hcc : c₁' = c₂ := Read.det hc₂r (.base rfl rfl)
      subst hcc
      have hcc' : c₁' = c' := Option.some.inj (hc₂.symm.trans hyc)
      subst hcc'
      obtain ⟨c₀, hyc₀, hc₀⟩ := Read.cons_iff.mp hc
      have hc₀c : c = c₀ := Read.det hc₀ (.base rfl rfl)
      subst hc₀c
      obtain ⟨y₂, hy₂, hrn⟩ := hr.split
      have hy₂y : y₂ = y := Read.det hy₂ hy
      subst hy₂y
      obtain ⟨c₃, hc₃, hcn⟩ := Read.cons_iff.mp hrn
      have hc₃c : c₃ = c := Option.some.inj (hc₃.symm.trans hyc₀)
      subst hc₃c
      have hct₀ : y₂.IsContentContainer := (hwy.isContentContainer_cons).mp hct
      obtain ⟨y₄, hy₄, hrest⟩ := (show Read root (Q₀ ++ e :: (S₁ ++ T)) u' by
        simpa only [List.append_assoc, List.cons_append] using huT).split
      have hy₄y : y₄ = y₂ := Read.det hy₄ hy₂
      subst hy₄y
      obtain ⟨c₄, hc₄, hcu⟩ := Read.cons_iff.mp hrest
      have hc₄c : c₄ = c₃ := Option.some.inj (hc₄.symm.trans hyc₀)
      subst hc₄c
      have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: (S₁ ++ T)) := by
        have h₁ := Write.forgetFreeAlong_insert_back (T := T) hw hk₀ hr
          (by simpa only [List.append_assoc, List.cons_append] using hfree)
        simpa only [List.append_assoc, List.cons_append] using h₁
      obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e (S₁ ++ T) y₄ c₄ u' hmem₀
        hvis₀ hy₄ hct₀ hyc₀ hcu hfree₀ hmb ⟨a, ha, hfz, hh₀⟩
      rcases List.prefix_or_prefix_of_prefix (List.prefix_append S₁ T)
          (show R₁ <+: S₁ ++ T from ⟨R₂, hR.symm⟩) with ⟨T₁, hT₁⟩ | ⟨U, hU⟩
      · -- the cover is at or below `n`: it moves below `k`
        subst hT₁
        have hT : T = T₁ ++ R₂ := by
          rw [List.append_assoc] at hR
          exact List.append_cancel_left hR
        subst hT
        obtain ⟨m, hm, hmT⟩ := hw₁.split
        have hmn : m = n := Read.det hm hcn
        subst hmn
        refine hcov (R₁ := S₁ ++ e₀ :: T₁) (R₂ := R₂) (by simp) ?_ hf
        exact hwc.readback.append (Read.cons_iff.mpr ⟨m, hk₀, hmT⟩)
      · -- the cover is above `k`: it keeps its path and its BC view
        subst hU
        rcases Write.read_fwd_insert hwc hcn hk₀ hto hw₁ with ⟨T', hT', hrd⟩ | ⟨-, w', hw', hwe'⟩
        · have hlen := congrArg List.length hT'
          simp only [List.length_append] at hlen
          have hU : U = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hT'0 : T' = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hU hT'0
          simp only [List.append_nil] at hrd hR
          have hR₂ : T = R₂ := List.append_cancel_left hR
          subst hR₂
          exact hcov (R₁ := R₁ ++ [e₀]) (R₂ := T) (by simp) hrd hf
        · refine hcov (R₁ := R₁) (R₂ := U ++ e₀ :: T) (Α := Α) (inside := inside) (by simp) hw' ?_
          rw [hwe']
          exact hf
    · have hct₀ : ∃ y, Read root Q₀ y ∧ y.IsContentContainer := by
        rcases Write.read_back_insert hw hk hr hy' with ⟨hQP, -⟩ | ⟨T, hQT, -⟩ | ⟨-, y, hy, hyy⟩
        · exact absurd (hQP ▸ List.prefix_refl P) hPQ
        · exact absurd (hQT ▸ List.prefix_append P (e₀ :: T)) hPQ
        · refine ⟨y, hy, ?_⟩
          rcases hyy with rfl | ⟨T, hT, -, hwT⟩
          · exact hct
          · cases T with
            | nil => exact absurd rfl hT
            | cons e₁ T => exact (hwT.isContentContainer_cons).mp hct
      obtain ⟨y, hy, hct₀⟩ := hct₀
      obtain ⟨y₂, hy₂, hrest⟩ := hu₀.split
      have hy₂y : y₂ = y := Read.det hy₂ hy
      subst hy₂y
      obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
      have hfacts : a ∈ u.hardInitLfts ∧
          ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
        rcases huu with rfl | ⟨T, hT, -, hwT⟩
        · exact ⟨ha, hmb⟩
        · cases T with
          | nil => exact absurd rfl hT
          | cons e₁ T =>
              refine ⟨hwT.hardInitLfts_cons ▸ ha, fun ℓ α₀ α τ_p_0 τ_p w hu => ?_⟩
              obtain ⟨w', rfl⟩ := hwT.mutBorrow_cons hu
              exact hmb _ _ _ _ _ _ rfl
      have hfree₀ := Write.forgetFreeAlong_back_above hw
        (fun e' S hS => hPZ ⟨e' :: S, hS.symm⟩) hfree
      obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y₂ c u hmem₀ hvis₀ hy₂ hct₀
        hyc₀ hcu hfree₀ hfacts.2 ⟨a, hfacts.1, hfz, hh₀⟩
      rcases Write.read_fwd_insert hw hr hk₀ hto (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩))
        with ⟨T, hT, -⟩ | ⟨-, w', hw', hwe⟩
      · refine absurd ⟨T ++ R₂, ?_⟩ hPZ
        rw [hR, ← List.append_assoc, ← hT]
        simp
      · obtain ⟨y₃, hy₃, hrest'⟩ := hw'.split
        have hy₃y : y₃ = y' := Read.det hy₃ hy'
        subst hy₃y
        obtain ⟨c₃, hc₃, hcw⟩ := Read.cons_iff.mp hrest'
        have hc₃c : c₃ = c' := Option.some.inj (hc₃.symm.trans hyc)
        subst hc₃c
        refine hcov (Α := Α) (inside := inside) hR hcw ?_
        rw [hwe]
        exact hf

/-- `Env.OuterRevealedCovered.insert_wfCtx` from the hidden lifetimes alone. Read off the
    body `Γ ∪ {hidden(Ω), ∅}` (`Env.wfCtx_congr_hidden`). -/
theorem Env.OuterRevealedCovered.insert {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {root root' n k : Value} {P : PathElems} {e₀ : PathElem}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P k root')
    (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n) (hk₀ : k.childAt e₀ = some n)
    (hnc : ¬ k.IsContentContainer) (hhard : k.hardInitLfts = ∅) (hto : k.toBC = n.toBC)
    (hhid : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i root') :=
  Env.OuterRevealedCovered.insert_wfCtx h hl hr hw hk hk₀ hnc hhard hto
    hhid (Env.wfCtx_congr_hidden Γ hhid)

theorem PathElems.Disjoint.append_right {P Q : PathElems} (h : PathElems.Disjoint P Q)
    (S : PathElems) : PathElems.Disjoint P (Q ++ S) := by
  refine ⟨fun hP => ?_, fun hQ => h.2 ((List.prefix_append Q S).trans hQ)⟩
  rcases List.prefix_or_prefix_of_prefix hP (List.prefix_append Q S) with h' | h'
  · exact h.1 h'
  · exact h.2 h'

/-- **`outer_revealed_covered` across a write off the typed containers**: replacing, in a binding,
    a leaf `n` by a leaf `nv` that is not a typed container, at a path `P` along which no node is
    a typed container, keeps `outer_revealed_covered`: a typed container of the target lies off
    `P`, and so does everything below it. Here `hW` transports the
    `Env.wfCtx` of the source to the target. -/
theorem Env.OuterRevealedCovered.write_offContainers_wfCtx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hnc : ∀ Q y, Q <+: P → Read root Q y → ¬ y.IsContentContainer)
    (hleaf : ¬ nv.IsContentContainer ∧ ∀ e, nv.childAt e = none)
    (hnleaf : ∀ e, n.childAt e = none)
    (hhid : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden)
    (hW : Env.wfCtx Γ (Ω.update i root') = Env.wfCtx Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb ⟨a, ha, hfz, hh⟩
  have hh₀ : a ∉ Ω.hidden := fun h' => hh ((hhid a).mpr h')
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
      h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb ⟨a, ha, hfz, hh₀⟩
    refine ⟨R₁, R₂, w, hR, hw₁, Α, inside, ?_⟩
    rw [hW]
    exact hf
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hnotext : ¬ P <+: Q₀ := by
    rintro ⟨S, rfl⟩
    obtain ⟨m, hm, hmS⟩ := hy'.split
    have hmn : m = nv := Read.det hm hw.readback
    subst hmn
    cases S with
    | nil => exact hleaf.1 ((Read.det hmS (.base rfl rfl)) ▸ hct)
    | cons e₁ S =>
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hmS
        rw [hleaf.2] at hd
        cases hd
  have hnotpre : ¬ Q₀ <+: P := by
    intro hQP
    obtain ⟨y, hy, hyy⟩ := Write.read_back_swap hw hr (fun e => by rw [hleaf.2, hnleaf]) hy'
    rcases hyy with rfl | ⟨hQ, -⟩ | ⟨T, hT, -, hwT⟩
    · exact hnc Q₀ y' hQP hy hct
    · exact hnotext (hQ ▸ List.prefix_refl Q₀)
    · cases T with
      | nil => exact hT rfl
      | cons e₁ T => exact hnc Q₀ y hQP hy ((hwT.isContentContainer_cons).mp hct)
  have hd : PathElems.Disjoint P Q₀ := ⟨hnotext, hnotpre⟩
  have hy₀ : Read root Q₀ y' := (Write.read_disjoint_value hw hd).mp hy'
  have hvis₀ : root.VisibleAlong Q₀ :=
    (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
  have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: R) :=
    Write.forgetFreeAlong_back_above hw (fun e' S hS => (hd.append_right (e :: R)).1
      ⟨e' :: S, hS.symm⟩) hfree
  obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
    h x root Q₀ e R y' c' u' hmem₀ hvis₀ hy₀ hct hyc hu hfree₀ hmb ⟨a, ha, hfz, hh₀⟩
  refine ⟨R₁, R₂, w, hR, hw₁, Α, inside, ?_⟩
  rw [hW]
  exact hf

/-- `Env.OuterRevealedCovered.write_offContainers_wfCtx` from the hidden lifetimes alone. Read off the
    body `Γ ∪ {hidden(Ω), ∅}` (`Env.wfCtx_congr_hidden`). -/
theorem Env.OuterRevealedCovered.write_offContainers {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hnc : ∀ Q y, Q <+: P → Read root Q y → ¬ y.IsContentContainer)
    (hleaf : ¬ nv.IsContentContainer ∧ ∀ e, nv.childAt e = none)
    (hnleaf : ∀ e, n.childAt e = none)
    (hhid : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i root') :=
  Env.OuterRevealedCovered.write_offContainers_wfCtx h hl hr hw hnc hleaf hnleaf
    hhid (Env.wfCtx_congr_hidden Γ hhid)

end BorrowCheck.LLBCA

end
