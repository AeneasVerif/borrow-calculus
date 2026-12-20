module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin

/-!
# The kill-step carry across Reorg-PinDeadMutableBorrow at an invisible path

Proof-only (the PIN step of the fold's pin pass, `fold_pass_pin`). The pinned node keeps the
children, the BC view and the hard initial lifetimes (none) of the dead borrow it replaces; it is
a typed container whose content is no longer visible. At an invisible path, a borrow below the
pin is one of the source with the same value, invisible, with the same folded ancestors hiding a
lifetime, and inside no folded value not hiding one. So every component of `Env.KillCarry` is
carried, for any tracked sets.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The bindings of the frames at depth `k` are those of the environment past the offset. -/
theorem Env.iterate_outFrames_getElem? (k : Nat) (Ω : Env) (p : Nat) :
    (Env.outFrames^[k] Ω).bindings[p]? = Ω.bindings[p + Env.outOffset k Ω]? := by
  induction k generalizing Ω p with
  | zero => simp [Env.outOffset]
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih, Env.outOffset]
      have h := Env.outFrames_getElem?_of_ge (Ω := Ω)
        (i := p + Env.outOffset k Ω.outFrames + Ω.curFrame.bindings.length) (by omega)
      rw [Nat.add_sub_cancel] at h
      rw [h]
      congr 1
      omega

/-- A path along which the value of its binding is not visible stays so at the depth where it
    lies. -/
theorem Env.not_visibleAlong_iterate {Ω : Env} {π π' : Path} (k : Nat)
    (hnv : ∀ b root, Ω.bindings[π.pos]? = some (b, root) → ¬ root.VisibleAlong π.projs)
    (hp : π'.pos + Env.outOffset k Ω = π.pos) (hq : π'.projs = π.projs) :
    ∀ b root, (Env.outFrames^[k] Ω).bindings[π'.pos]? = some (b, root) →
      ¬ root.VisibleAlong π'.projs := by
  intro b root hget
  rw [Env.iterate_outFrames_getElem?, hp] at hget
  exact hq ▸ hnv b root hget

/-- `¬ VisiblePath` from the binding form. -/
theorem Env.not_visiblePath_of_binding {Ω : Env} {π : Path}
    (hnv : ∀ b root, Ω.bindings[π.pos]? = some (b, root) → ¬ root.VisibleAlong π.projs) :
    ¬ Ω.VisiblePath π := fun ⟨_, v, hget, hvis⟩ => hnv _ v hget hvis

section Pin

variable {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}

private theorem pin_child (e : PathElem) :
    (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w).childAt e =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).childAt e :=
  (pin_childAt e).symm

private theorem pin_read {S : PathElems} {e : PathElem} {r : Value} :
    Read (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) (e :: S) r ↔
      Read (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (e :: S) r := by
  rw [Read.cons_iff, Read.cons_iff, pin_child]

/-- Below a pin, the folded ancestors hiding a lifetime are the source's. -/
theorem EnvWrite.insideFoldedHiding_pin {E E' : Env} {π : Path}
    (hr : EnvRead E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hw : EnvWrite E π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) E')
    (e : PathElem) (S : PathElems) {a : Lifetime}
    (h : E.InsideFoldedHiding (π ++ (e :: S)) a) : E'.InsideFoldedHiding (π ++ (e :: S)) a := by
  have hself := hw.insideFoldedHiding_iff π (fun e S h => by
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
    simp at h') (α₀ := a)
  rcases h.append_cases hr with h | ⟨b, e', S', r, hT, hra, hf⟩
  · exact (hself.mpr h).append _
  · cases b with
    | nil =>
        obtain ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, -⟩ := hf
        cases Read.det hra (.base rfl rfl)
    | cons b₀ b' =>
        rw [hT]
        exact Env.InsideFoldedHiding.of_read hw.read_written (pin_read.mpr hra) hf

/-- Below a pin, no position is inside a folded value not hiding a lifetime: the pinned node has
    no visible child, and is not visible up to folded values below it. -/
theorem EnvWrite.not_insideFoldedNotHiding_pin {E E' : Env} {π : Path}
    (hw : EnvWrite E π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) E')
    (e : PathElem) (S : PathElems) (a : Lifetime) :
    ¬ E'.InsideFoldedNotHiding (π ++ (e :: S)) a := by
  rintro ⟨⟨fp, Q⟩, k, S₀, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrf, -, hυ, hvυ⟩
  obtain ⟨πp, πP⟩ := π
  change fp = πp at hpos
  subst hpos
  change πP ++ e :: S = Q ++ PathElem.field k :: S₀ at hQ
  have hrπ : EnvRead E' ⟨fp, πP⟩ (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) :=
    hw.read_written
  rcases List.append_eq_append_iff.mp hQ with ⟨c', hQc, hrest⟩ | ⟨c', hπc, hrest⟩
  · -- the folded value is at or below the pin
    subst hQc
    obtain ⟨x, v, hv, hvis⟩ := hvf
    obtain ⟨hl, hrd⟩ := hrπ
    change E'.bindings[fp]? = _ at hv
    have hl' : E'.lookup fp = some v := by simp [Env.lookup, hv]
    obtain rfl := Option.some.inj (hl'.symm.trans hl)
    change v.VisibleAlongUpToFolded (πP ++ c') at hvis
    cases c' with
    | nil =>
        obtain ⟨hl₂, hrd₂⟩ := hrf
        change E'.lookup fp = some _ at hl₂
        obtain rfl := Option.some.inj (hl₂.symm.trans hl)
        simp only [List.append_nil] at hrd₂
        cases Read.det hrd hrd₂
    | cons c₀ c'' =>
        have h' := ((Read.visibleAlongUpToFolded_append hrd _).mp hvis).2
        cases c₀ with
        | deref | loan | cycle | bot | var | field | ifThenElse =>
            simp [Value.VisibleAlongUpToFolded] at h'
  · -- the folded value is strictly above the pin: its field path crosses the pin
    cases c' with
    | nil =>
        simp only [List.append_nil] at hπc
        subst hπc
        obtain ⟨hl₂, hrd₂⟩ := hrf
        obtain ⟨hl, hrd⟩ := hrπ
        obtain rfl := Option.some.inj (hl₂.symm.trans hl)
        cases Read.det hrd hrd₂
    | cons c₀ c'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        subst hπc
        obtain ⟨hl₂, hrd₂⟩ := hrf
        obtain ⟨hl, hrd⟩ := hrπ
        obtain rfl := Option.some.inj (hl₂.symm.trans hl)
        obtain ⟨m, hm, hmr⟩ := Read.split hrd
        obtain rfl := Read.det hm hrd₂
        obtain ⟨υ', hυ', hυr⟩ := Read.cons_iff.mp hmr
        simp only [Value.childAt, hυ, Option.some.injEq] at hυ'
        subst hυ'
        have h' := ((Read.visibleAlong_append hυr (e :: S)).mp hvυ).2
        simp [Value.VisibleAlong] at h'

/-- **The clauses below a pin at an invisible path**, from the source's. -/
theorem Env.CallerKillStepsBelow.of_pin {Γ : BC.LftCtx} {F : Finset Lifetime} {X : List Lifetime}
    {E E' : Env} {π : Path} (hpre : Env.KillStepsOutside D Δ Γ F X E)
    (hr : EnvRead E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hw : EnvWrite E π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) E')
    (hnv : ¬ E.VisiblePath π) :
    Env.CallerKillStepsBelow D Δ Γ F X E' π := by
  intro S ℓ' a₀ α τ_p_0' τ_p' w' hx _ hout hF hfr hfold
  obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
  obtain rfl := EnvRead.det hv₁ hw.read_written
  cases S with
  | nil => cases Read.det hrx (.base rfl rfl)
  | cons e S =>
      have hout₀ : E.OutsideCurFrame (π ++ (e :: S)) := by
        cases hw with
        | base _ _ hΩ =>
            subst hΩ
            unfold Env.OutsideCurFrame at hout ⊢
            rw [Env.curFrame_bindings_length_update] at hout
            exact hout
      have hnv₀ : ¬ E.VisiblePath (π ++ (e :: S)) := fun hv =>
        hnv ((hr.visiblePath_append _).mp hv).1
      have h := hpre _ ℓ' a₀ α τ_p_0' τ_p' w' (EnvRead.append hr (pin_read.mp hrx)) hnv₀ hout₀ hF
        hfr (hfold.imp_right fun hn hi => hn (EnvWrite.insideFoldedHiding_pin hr hw e S hi))
      exact ⟨fun hc => h.1 (hc.imp_right fun hi =>
        absurd hi (EnvWrite.not_insideFoldedNotHiding_pin hw e S a₀)), h.2⟩

/-- **The outer-view clauses below a pin at an invisible path**, from the source's. -/
theorem Env.CallerKillStepsVBelow.of_pin {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx}
    {E E' : Env} {π : Path} (hpre : Env.CallerKillStepsV D Δ P Θ E)
    (hr : EnvRead E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hw : EnvWrite E π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) E')
    (hnv : ¬ E.VisiblePath π) :
    Env.CallerKillStepsVBelow D Δ P Θ E' π := by
  intro S ℓ' a₀ a τ_p_0' τ_p' w' hx _ hout hP
  obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
  obtain rfl := EnvRead.det hv₁ hw.read_written
  cases S with
  | nil => cases Read.det hrx (.base rfl rfl)
  | cons e S =>
      have hout₀ : E.OutsideCurFrame (π ++ (e :: S)) := by
        cases hw with
        | base _ _ hΩ =>
            subst hΩ
            unfold Env.OutsideCurFrame at hout ⊢
            rw [Env.curFrame_bindings_length_update] at hout
            exact hout
      exact hpre _ ℓ' a₀ a τ_p_0' τ_p' w' (EnvRead.append hr (pin_read.mp hrx))
        (fun hv => hnv ((hr.visiblePath_append _).mp hv).1) hout₀ hP

/-- **The carried covers across a pin at an invisible path** (in one environment): as
    `Env.RevealPayload.swap`, the pinned node, a typed container with no hard initial lifetime,
    being neither a tracked node nor a visible container. -/
theorem Env.RevealPayload.pin {G : BC.LftCtx} {F : Finset Lifetime} {Ω : Env} {i : Nat}
    {root root' : Value} {P : PathElems}
    (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hw : Write root P (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) root')
    (hnv : ¬ root.VisibleAlong P) :
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct' hyc hu hfree hmb' ⟨a, ha, haF⟩
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct' hyc hu hfree hmb' ⟨a, ha, haF⟩
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hchild : ∀ e, (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w).childAt e =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).childAt e := pin_child
  have hvc : ∀ e c, (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w).visibleChildAt e =
      some c → (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).visibleChildAt e = some c := by
    intro e c hc
    cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.visibleChildAt] at hc
  have hfs : ∀ e, (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w).forgetSourceAt e = none →
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).forgetSourceAt e = none := by
    intro e _
    cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl
  have hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular
      (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w).toBC
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC := fun _ => by
    simp only [Value.toBC]
    exact BC.SubtypeM.reflOld rfl
  have hpre := Write.forgettable_pre_or hr hsub (.inr (by simp only [Value.toBC]))
  have hvis₀ := Write.visibleAlong_back_swap hw hr hvc Q₀ hvis
  obtain ⟨y, hy, hyy⟩ := Write.read_back_swap hw hr hchild hy'
  have hct₀ : y.IsContentContainer := by
    rcases hyy with rfl | ⟨hQ, rfl⟩ | ⟨T, hT, -, hwT⟩
    · exact hct'
    · subst hQ
      exact absurd hvis₀ hnv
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
    rcases huu with rfl | ⟨-, rfl⟩ | ⟨T, hT, -, hwT⟩
    · exact ⟨ha, hmb'⟩
    · simp [Value.hardInitLfts] at ha
    · cases T with
      | nil => exact absurd rfl hT
      | cons e₁ T =>
          refine ⟨hwT.hardInitLfts_cons ▸ ha, fun ℓ α₀ α τ_p_0 τ_p w hu => ?_⟩
          obtain ⟨w', rfl⟩ := hwT.mutBorrow_cons hu
          exact hmb' _ _ _ _ _ _ rfl
  have hfree₀ := Write.forgetFreeAlong_back_swap hchild hfs hw hr hfree
  obtain ⟨R₁, R₂, w₁, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y c u hmem₀ hvis₀ hy hct₀ hyc₀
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

/-- **`Env.KillCarry` across Reorg-PinDeadMutableBorrow at an invisible path** (any frame, any
    tracked sets), the hidden lifetimes and the anchor pairs being kept. -/
theorem Env.KillCarry.pin {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) Ω')
    (hnv : ∀ b root, Ω.bindings[π.pos]? = some (b, root) → ¬ root.VisibleAlong π.projs)
    (hh : Ω'.hidden = Ω.hidden) (ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ Ω' = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) ha
      (by cases hw with | base _ _ hΩ => subst hΩ; exact Env.upConstraints_update _ _ _)
  have hto : (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w).toBC =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC := by simp only [Value.toBC]
  have hold : Env.KillCarryOld D Δ L Φ Ξ Ω Ξ Ω' := by
    refine ⟨Env.KillStepsCarry.one_write (hvw := .inr hto) hr hw
        (fun _ => by rw [hto]; exact BC.Subtype.refl' _)
        (hctx Ξ).symm fun k F _ hk π' hp hq => ?_, ?_, ?_, ?_,
      Env.AnchCarryP_m155I.of_envWrite_m167B hr hw (fun _ root out _ hrd hwr =>
        Value.AnchRootStep_m167B.of_write hrd hwr
          (Write.toBC_lifetimes_mono hwr hrd (by rw [hto]))
          (by simp [Value.initLfts]) fun G _ h => h.pin_m160A hrd hwr)
        fun p hp => (ha p).mpr hp⟩
    · obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
      exact Env.CallerKillStepsBelow.of_pin hk.toRun hr' hw'
        (Env.not_visiblePath_of_binding (Env.not_visibleAlong_iterate k hnv hp hq))
    · refine Env.RevealCarry.of_write hr hw (by rw [hctx]; exact BC.Ctx.Le.refl _)
        fun k _ π' _ hp hq hr' hw' h => Env.RevealPayload.envWrite hr' hw'
          fun root _ hl hrd hwr => h.pin hl hrd hwr ?_
      obtain ⟨⟨b, r⟩, hget, hb⟩ := Option.map_eq_some_iff.mp hl
      change r = root at hb
      subst hb
      exact Env.not_visibleAlong_iterate k hnv hp hq b r hget
    · exact Env.FrzCarry.of_write hr hw (by simp [Value.initLfts]) (fun p hp => (ha p).mpr hp)
    · refine .ofReal (Env.KillStepsCarryV.of_pairs_m290B fun k _ _ hk => ?_)
      rw [hctx]
      exact Env.CallerKillStepsV.iterate_write k hr hw
        (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto)
        (fun π' hp hq _ => by
          obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
          exact Env.CallerKillStepsVBelow.of_pin hk hr' hw'
            (Env.not_visiblePath_of_binding (Env.not_visibleAlong_iterate k hnv hp hq))) hk
  exact Env.KillCarry.ofOld hold (Env.OuterFormsCarry.touch_TODO (.pin hr hw hnv hh ha))

end Pin

end BorrowCheck.LLBCA.Call

end
