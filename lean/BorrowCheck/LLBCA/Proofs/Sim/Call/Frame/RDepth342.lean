module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.REnd302
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarry297

/-!
# The reach-tracked forms at a depth (round m342B, R5 of `reports/bc3-wI-m311.md`)

The caller carry `Env.RCarry_m297A` reads the reach-tracked clause family `Env.RFormsX_m297A` at
the frames below every depth `k` (`Env.outFrames^[k] Ω`); the End's carry of the forms
(`ReorgEnd.rFormsG_walkExit_m302A`, the exit pass's step contract) works on the whole environment,
at the positions of the frames below depth `k` (`Call.Env.outOffset (k + 1) Ω ≤ π.pos`). This file
translates between the two (`Env.RFormsS_m297A.toSK_m342`, `Env.RFormsSK_m342.toS_m342`), gives the
unexposedness the End's lemmas ask from P3-N at the selection tracked at depth `k`
(`Env.TrackedUnexposed.selUnexposed_m342`), and that P3-N from P3-NR at the source of a callee's
step (`Env.TrackedUnexposedR_m210C.exAt_m342`: unique roots, `Env.reach_inter_m342`, a twin of
`Env.reach_inter_m297A` low enough for B8). It also states the End's carry with the gate kept
(`Env.RCarryG_m342`, B8's conclusion); the gate is removed downstream
(`Env.RCarryG_m342.toR_m342`, `Call/Frame/RGate342.lean`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### Positions of the frames below a depth -/

/-- A read in the frames below depth `k` is a read of the environment at the shifted position. -/
theorem Env.envRead_iterate_iff_m342 {E : Env} {k : Nat} {π : Path} {v : Value} :
    EnvRead (Env.outFrames^[k] E) π v ↔
      EnvRead E ⟨Call.Env.outOffset k E + π.pos, π.projs⟩ v := by
  simp only [EnvRead.iff_bindings, Env.iterate_outFrames_getElem?]

/-- A visible path of the frames below depth `k` is a visible path of the environment at the
    shifted position. -/
theorem Env.visiblePath_iterate_iff_m342 {E : Env} {k : Nat} {π : Path} :
    (Env.outFrames^[k] E).VisiblePath π ↔
      E.VisiblePath ⟨Call.Env.outOffset k E + π.pos, π.projs⟩ := by
  simp only [Env.VisiblePath, Env.iterate_outFrames_getElem?]

/-- A position of the frames below depth `k` (and below their current frame) in the
    environment. -/
theorem Env.outsideCurFrame_iterate_iff_m342 {E : Env} {k : Nat} {π : Path} :
    (Env.outFrames^[k] E).OutsideCurFrame π ↔
      Call.Env.outOffset (k + 1) E ≤ Call.Env.outOffset k E + π.pos := by
  unfold Env.OutsideCurFrame
  rw [Env.outOffset_succ_m342]
  omega

/-- The position of `π` from the frames below depth `k` on. -/
theorem Env.path_shift_m342 {E : Env} {k : Nat} {π : Path}
    (h : Call.Env.outOffset (k + 1) E ≤ π.pos) :
    (⟨Call.Env.outOffset k E + (π.pos - Call.Env.outOffset k E), π.projs⟩ : Path) = π := by
  have hsucc := Env.outOffset_succ_m342 k E
  obtain ⟨p, Q⟩ := π
  simp only at h ⊢
  congr 1
  omega

/-! ### The forms at a depth -/

/-- **The forms of the frames below depth `k`, read in the environment**. -/
theorem Env.RFormsS_m297A.toSK_m342 {k : Nat} {S H : Finset Lifetime} {Θ : LftCtx} {E : Env}
    (h : Env.RFormsS_m297A D Δ S H Θ (Env.outFrames^[k] E)) :
    Env.RFormsSK_m342 D Δ k S H Θ E := by
  refine ⟨fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS => ?_,
    fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS => ?_⟩
  · have he := Env.path_shift_m342 hout
    refine h.1 ⟨π.pos - Call.Env.outOffset k E, π.projs⟩ ℓ α₀ a τ_p_0 τ_p w ?_ ?_ ?_ hS
    · rw [Env.envRead_iterate_iff_m342, he]; exact hr
    · rw [Env.visiblePath_iterate_iff_m342, he]; exact hnv
    · rw [Env.outsideCurFrame_iterate_iff_m342]
      have hsucc := Env.outOffset_succ_m342 k E
      simp only; omega
  · have he := Env.path_shift_m342 hout
    refine h.2 ⟨π.pos - Call.Env.outOffset k E, π.projs⟩ ℓ α₀ a τ_p_0 τ_p w ?_ ?_ ?_ hS
    · rw [Env.envRead_iterate_iff_m342, he]; exact hr
    · rw [Env.visiblePath_iterate_iff_m342, he]; exact hnv
    · rw [Env.outsideCurFrame_iterate_iff_m342]
      have hsucc := Env.outOffset_succ_m342 k E
      simp only; omega

/-- **The forms of the environment at depth `k`, read in the frames below depth `k`**. -/
theorem Env.RFormsSK_m342.toS_m342 {k : Nat} {S H : Finset Lifetime} {Θ : LftCtx} {E : Env}
    (h : Env.RFormsSK_m342 D Δ k S H Θ E) :
    Env.RFormsS_m297A D Δ S H Θ (Env.outFrames^[k] E) :=
  ⟨fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS =>
      h.1 ⟨Call.Env.outOffset k E + π.pos, π.projs⟩ ℓ α₀ a τ_p_0 τ_p w
        (Env.envRead_iterate_iff_m342.mp hr)
        (fun hv => hnv (Env.visiblePath_iterate_iff_m342.mpr hv))
        (Env.outsideCurFrame_iterate_iff_m342.mp hout) hS,
    fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS =>
      h.2 ⟨Call.Env.outOffset k E + π.pos, π.projs⟩ ℓ α₀ a τ_p_0 τ_p w
        (Env.envRead_iterate_iff_m342.mp hr)
        (fun hv => hnv (Env.visiblePath_iterate_iff_m342.mpr hv))
        (Env.outsideCurFrame_iterate_iff_m342.mp hout) hS⟩

/-- The views below their initial lifetimes, in the frames below depth `k`. -/
theorem Env.viewLe_iterate_m342 {k : Nat} {Θ : LftCtx} {E : Env}
    (hvl : ∀ {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead E π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → BC.LftLe Θ (some a) (some α₀))
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead (Env.outFrames^[k] E) π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) :
    BC.LftLe Θ (some a) (some α₀) :=
  hvl (Env.envRead_iterate_iff_m342.mp hr)

/-- Fewer subjects and a weaker typing context keep the gated forms. -/
theorem Env.RFormsG_m297A.mono_m342 {k : Nat} {S S' H : Finset Lifetime} {Θ Θ' : LftCtx}
    {E : Env} (h : Env.RFormsG_m297A D Δ k S H Θ E) (hS : S' ⊆ S) (hle : BC.Ctx.Le Θ Θ') :
    Env.RFormsG_m297A D Δ k S' H Θ' E :=
  ⟨fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hs hfc =>
      HasType.mono (hle.kill _) (h.1 π ℓ α₀ a τ_p_0 τ_p w hr hnv hout (hS hs) hfc),
    fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hs =>
      HasType.mono (hle.kill _) (h.2 π ℓ α₀ a τ_p_0 τ_p w hr hnv hout (hS hs))⟩

/-! ### Unique roots (twins of `transGen_det_m279I`, `Env.reach_inter_m297A`) -/

/-- Two paths of a backward-deterministic relation ending at the same point are nested (twin of
    `transGen_det_m279I`). -/
theorem transGen_det_m342 {α : Type} {R : α → α → Prop}
    (hdet : ∀ u u' w, R u w → R u' w → u = u') {x c : α}
    (hx : Relation.ReflTransGen R x c) :
    ∀ {a : α}, Relation.TransGen R a c →
      Relation.ReflTransGen R a x ∨ Relation.TransGen R x a := by
  induction hx with
  | refl =>
      intro a ha
      exact .inl ha.to_reflTransGen
  | tail hxb hbc ih =>
      intro a ha
      obtain ⟨b', hab', hb'c⟩ := Relation.TransGen.tail'_iff.mp ha
      obtain rfl := hdet _ _ _ hb'c hbc
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab' with rfl | hab
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxb with rfl | hxa
        · exact .inl .refl
        · exact .inr hxa
      · exact ih hab

open scoped Classical in
/-- **A hidden lifetime has one anchor** (twin of `Env.anchor_unique`). -/
theorem Env.anchor_unique_m342 {Ω : Env} (hnd : Ω.hidden.Nodup) {ζ ζ' η : Lifetime}
    (h : (ζ, η) ∈ Ω.anchors) (h' : (ζ', η) ∈ Ω.anchors) : ζ = ζ' := by
  have key : ∀ {ζ}, (ζ, η) ∈ Ω.anchors → ∃ f ∈ Ω.folds, f.2 = some ζ ∧ η ∈ f.1 := by
    intro ζ h
    obtain ⟨f, hf, hp⟩ := List.mem_flatMap.mp h
    simp only [foldAnchors, List.mem_flatMap, List.mem_map, Option.mem_toList] at hp
    obtain ⟨z, hz, x, hx, he⟩ := hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨f, hf, Option.mem_def.mp hz, hx⟩
  obtain ⟨f, hf, hz, hx⟩ := key h
  obtain ⟨f', hf', hz', hx'⟩ := key h'
  by_cases he : f = f'
  · subst he
    rw [hz] at hz'
    exact Option.some.inj hz'
  · rw [Env.hidden_eq_folds, List.nodup_flatMap] at hnd
    have : Std.Symm (Function.onFun List.Disjoint fun x : List Lifetime × Option Lifetime => x.1) :=
      ⟨fun _ _ h => List.Disjoint.symm h⟩
    exact absurd hx' (List.disjoint_left.mp (hnd.2.forall hf hf' he) hx)

/-- **A hidden lifetime is reached from a single non-hidden root** (twin of
    `Env.reach_inter_m297A`). -/
theorem Env.reach_inter_m342 {Ω : Env} (hnd : Ω.hidden.Nodup) {F G : Finset Lifetime}
    (hFh : ∀ z ∈ F, z ∉ Ω.hidden) (hGh : ∀ z ∈ G, z ∉ Ω.hidden) {α₀ : Lifetime}
    (h₁ : α₀ ∈ Ω.reach F) (h₂ : α₀ ∈ Ω.reach G) : ∃ z ∈ F, z ∈ G := by
  obtain ⟨r, hr, hp⟩ := Env.mem_reach.mp h₁
  obtain ⟨s, hs, hq⟩ := Env.mem_reach.mp h₂
  have hdet : ∀ u u' v, (u, v) ∈ Ω.anchors → (u', v) ∈ Ω.anchors → u = u' :=
    fun _ _ _ h h' => Env.anchor_unique_m342 hnd h h'
  have htr : ∀ {ζ η : Lifetime}, Relation.TransGen (Env.AnchorStep Ω) ζ η →
      Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) ζ η :=
    fun h => Relation.TransGen.mono (fun _ _ h => h.1) _ _ h
  have hhid : ∀ {ζ η : Lifetime}, Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) ζ η →
      η ∈ Ω.hidden := fun h => by
    obtain ⟨c, -, hc⟩ := Relation.TransGen.tail'_iff.mp h
    exact Env.mem_hidden_of_mem_anchors hc
  rcases transGen_det_m342 hdet (htr hq).to_reflTransGen (htr hp) with hrs | hsr
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrs with rfl | hrs
    · exact ⟨s, hr, hs⟩
    · exact absurd (hhid hrs) (hGh s hs)
  · exact absurd (hhid hsr) (hFh r hr)

/-! ### Unexposedness at a depth -/

/-- **P3-N at a selection tracked at depth `k` makes it unexposed there** (the premise of the
    End's walk lemmas). -/
theorem Env.TrackedUnexposed.selUnexposed_m342 {k : Nat} {S : Finset Lifetime} {X : Env}
    (h : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) X) :
    Env.SelUnexposed_m297A D k (fun α₀ a => α₀ ∈ S ∨ a ∈ S) X := by
  intro π x root ℓ α₀ a τ_p_0 τ_p w hout hget hr hS
  have hsucc := Env.outOffset_succ_m342 k X
  have hle : Call.Env.outOffset k X ≤ π.pos := by omega
  have hget' : (Env.outFrames^[k] X).bindings[π.pos - Call.Env.outOffset k X]? =
      some (.named x, root) := by
    rw [Env.iterate_outFrames_getElem?, Nat.add_sub_cancel' hle]
    exact hget
  refine h k ⟨π.pos - Call.Env.outOffset k X, π.projs⟩ x root ℓ α₀ (some a) τ_p_0 τ_p w ?_ hget'
    hr (hS.imp (fun hα => ⟨hα, by simp [Env.exAt_m342]⟩)
      (fun ha => ⟨a, rfl, ha, by simp [Env.exAt_m342]⟩))
  unfold Env.OutsideCurFrame
  simp only
  omega

/-- **P3-N at the subjects reached from a tracked set, from P3-NR** (unique roots): at a source
    with P3-NR at `(L, Φ)`, the subjects reached from `F ⊆ L \ Φ k` are tracked at depth `k` by
    the reach-closed family — they are reached from `L`, and not from `Φ k` (an anchor chain has
    one root, `Env.reach_inter_m342`), nor in `Φ k` (they are hidden). -/
theorem Env.TrackedUnexposedR_m210C.exAt_m342 {L : Finset Lifetime} {Φ : Nat → Finset Lifetime}
    {Ω : Env} (hR : Env.TrackedUnexposedR_m210C D (fun _ => L) Φ Ω) (hnd : Ω.hidden.Nodup)
    (hLh : ∀ z ∈ L, z ∉ Ω.hidden) (hΦL : ∀ j, Φ j ⊆ L) {k : Nat} {F : Finset Lifetime}
    (hF : F ⊆ L \ Φ k) {S : Finset Lifetime} (hS : S ⊆ Ω.reach F) :
    Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω := by
  refine Env.TrackedUnexposed.tracked_mono hR fun j a ha hn => ?_
  by_cases hj : j = k
  · subst hj
    have haR : a ∈ Ω.reach F := hS ha
    have hah : a ∈ Ω.hidden := List.mem_toFinset.mp (Env.reach_subset_hidden Ω F haR)
    refine ⟨Finset.mem_union_right _
      (Env.reach_mono (fun z hz => (Finset.mem_sdiff.mp (hF hz)).1) haR), fun hm => ?_⟩
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hLh a (hΦL j hm) hah
    · obtain ⟨z, hzF, hzΦ⟩ := Env.reach_inter_m342 hnd
        (fun z hz => hLh z (Finset.mem_sdiff.mp (hF hz)).1) (fun z hz => hLh z (hΦL j hz)) haR hm
      exact (Finset.mem_sdiff.mp (hF hzF)).2 hzΦ
  · exact absurd (by simp [Env.exAt_m342, hj, ha]) hn

/-! ### The End's carry with the gate kept -/

/-- Proof-only (round m342B): **the reach-tracked carry of a step with the gate kept at the
    target** (B8's conclusion, `Env.RCarry_m297A` up to the gate): given P3-NR at the source for
    an exempt family `Φ` below `L`, at every depth `k`, for every `F ⊆ L \ Φ k`, the clause family
    of the source at the subjects reached from `F` gives the gated forms of the target at depth `k`
    at the subjects reached from `F` in the target, the source's hidden lifetimes as the
    selector, in the target's own context. -/
def Env.RCarryG_m342 (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Finset Lifetime) (Ξ : LftCtx)
    (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ Φ : Nat → Finset Lifetime, (∀ k, Φ k ⊆ L) → Env.TrackedUnexposedR_m210C D (fun _ => L) Φ Ω →
    ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L \ Φ k →
      Env.RFormsX_m297A D Δ (Ω.reach F) Ω.hidden.toFinset (Env.hctx Ξ.thaw Ω)
        (Env.outFrames^[k] Ω) →
      Env.RFormsG_m297A D Δ k (Ω'.reach F) Ω.hidden.toFinset (Env.hctx Ξ' Ω') Ω'

end BorrowCheck.LLBCA

end
