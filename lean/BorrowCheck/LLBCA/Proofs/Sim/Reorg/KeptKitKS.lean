module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeldLanded
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # The kill-step kit and the stored landing clauses across the pass's one-binding rewrites (round m197A)

Port of investigator m193C's kernel-checked scratch (`reports/bc3-wC-m193.md` cp. 2.4, plan round K2,
`Tests/M193CKSScratch.lean`, `Tests/M193CPromiseScratch.lean` of tree `w4`), additive:
- `Env.SimKitKS.of_keptOne_m197A`: `Env.SimKitKS` across a retarget of one binding `i` whose
  borrows off a set of positions `C` are kept (`Env.KeptFrom`), the positions `C` given by the
  kill-step twin `Env.PassRowsKS_m193C` of the pass rows. It is stated on the facts of
  `Env.RetargetFacts` it reads (anchors, hidden lifetimes, `Γ^Ω`, current-frame length), so that
  `Reorg/RetargetOne.lean` may import this file; the `Env.RetargetFacts` form is
  `Env.RetargetFacts.simKitKS_kept_m193C` (`Reorg/RetargetKeptKS.lean`). It is the replacement of
  the row `Env.SimKitOpen.subtypeRetargetKS` in `Env.RetargetFacts.simInvariantKept`
  (wired in round m200B: `Env.PassRowsAt`'s third component is `Env.PassRowsKS_m193C`).
- `Env.SimInvariant.outerLanding_botWrap_m193C` / `…outerLanding_deadRightMB_m193C`: both stored
  landing clauses across the write of a `⊥`-wrap, resp. a dead-right mutable-borrow wrap, at any
  place of any binding (from `Env.SimInvariant.outerCut_m98I`): the promise half that
  `simInvariantKept` takes from the row `Env.SimKitOpen.subtypeRetarget` at those moves
  (wired in round m200B as `simInvariantKept`'s `hplf`). -/

variable {D : BC.DeclCtx}

/-- The source position of a kept borrow: gates of the target give gates of the source. -/
theorem Env.KeptFrom.srcGates_m193C {Ω Ω' : Env} (hA : Ω'.anchors = Ω.anchors)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hex : ¬ Ω'.InsideFoldedHidingChain π' α₀) (ho : Ω'.OutsideCurFrame π')
    (hk : Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩) :
    ∃ P w, EnvRead Ω ⟨π'.pos, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ w.toBC = w'.toBC ∧
      ¬ Ω.VisiblePath ⟨π'.pos, P⟩ ∧ Ω.OutsideCurFrame ⟨π'.pos, P⟩ ∧
      ¬ Ω.InsideFoldedHidingChain ⟨π'.pos, P⟩ α₀ := by
  obtain ⟨b, v, v', hsrc, htgt, P, w, hrP, hnP, hwP, hHid, -⟩ := hk
  change w.toBC = w'.toBC at hwP
  have hread : EnvRead Ω ⟨π'.pos, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base (by simp [Env.lookup, hsrc]) hrP
  have hnvis : ¬ Ω.VisiblePath ⟨π'.pos, P⟩ := by
    rintro ⟨x, u, hu, hvu⟩
    change Ω.bindings[π'.pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    rcases hnP with hn | hn
    · cases hn
    · exact hn hvu
  have ho₀ : Ω.OutsideCurFrame ⟨π'.pos, P⟩ := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  have hT : ∀ β, Ω.InsideFoldedHiding ⟨π'.pos, P⟩ β → Ω'.InsideFoldedHiding π' β := by
    intro β hi
    obtain ⟨b₀, u, hu, hiu⟩ := Env.insideFoldedHiding_iff_along.mp hi
    change Ω.bindings[π'.pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    exact Env.insideFoldedHiding_iff_along.mpr ⟨b, v', htgt, hHid β hiu⟩
  have hex₀ : ¬ Ω.InsideFoldedHidingChain ⟨π'.pos, P⟩ α₀ := by
    refine fun hi => hex ?_
    rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hη, hi⟩
    · exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inl (hT α₀ hi))
    · have hi' := hT η hi
      have hηh : η ∈ Ω'.hidden := by
        obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, -, -, hrf, hm⟩ := hi'
        exact EnvRead.hidden_subset hrf η (by simp [Value.hidden, hm])
      exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inr ⟨η,
        Env.chain_of_hidden (fun p hp => by rw [hA]; exact hp)
          (fun y z h _ => Env.mem_hidden_of_mem_anchors (by rw [hA]; exact h)) hη hηh, hi'⟩)
  exact ⟨P, w, hread, hwP, hnvis, ho₀, hex₀⟩

/-- **The kill-step at `α₀` of an `outer_prot_kill_forms` subject kept from a source borrow.** -/
theorem Env.OuterProtKillForms.form_of_keptFrom_m193C {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hop : Env.OuterProtKillForms D Δ Γ Ω)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hA : Ω'.anchors = Ω.anchors) (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω'))
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    {π' : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hex : ¬ Ω'.InsideFoldedHidingChain π' α₀) (ho : Ω'.OutsideCurFrame π')
    (hh : α₀ ∈ Ω'.hidden.toFinset) (hp : α₀ ∈ Env.prot Γ Ω')
    (hfz : α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω')
    (hk : Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩) :
    HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p := by
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl fun p => by rw [hA]
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by rw [← hA]; exact hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by rw [hA]; exact hp)
  obtain ⟨P, w, hread, hwP, hnvis, ho₀, hex₀⟩ := hk.srcGates_m193C hA hcur hex ho
  have hform := hop ⟨π'.pos, P⟩ ℓ α₀ a τ_p_0 τ_p w hread hex₀ ho₀ hnvis
    (List.mem_toFinset.mpr ((hH _).mp (List.mem_toFinset.mp hh))) (hP ▸ hp) (hF ▸ hfz)
  unfold HasType at hform ⊢
  rw [hwP] at hform
  exact hform.mono (hle.kill (some α₀))

/-- **The kill-step at the view of a P2-K-H subject kept from a source borrow** (round m287A;
    twin of `Env.OuterProtKillForms.form_of_keptFrom_m193C`). -/
theorem Env.OuterProtKillFormsH_m281I.form_of_keptFrom_m287A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hop : Env.OuterProtKillFormsH_m281I D Δ Γ Ω)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hA : Ω'.anchors = Ω.anchors) (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω'))
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    {π' : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (ho : Ω'.OutsideCurFrame π')
    (ha : a ∈ Ω'.hidden.toFinset) (hp : a ∈ Env.prot Γ Ω')
    (hfz : a ∉ Env.frz Γ Ω') (hne : a ≠ α₀)
    (hk : Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩) :
    HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p := by
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl fun p => by rw [hA]
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by rw [← hA]; exact hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by rw [hA]; exact hp)
  obtain ⟨b, v, v', hsrc, _, P, w, hrP, hnP, hwP, -, -⟩ := hk
  change w.toBC = w'.toBC at hwP
  have hread : EnvRead Ω ⟨π'.pos, P⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    .base (by simp [Env.lookup, hsrc]) hrP
  have hnvis : ¬ Ω.VisiblePath ⟨π'.pos, P⟩ := by
    rintro ⟨x, u, hu, hvu⟩
    change Ω.bindings[π'.pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    rcases hnP with hn | hn
    · cases hn
    · exact hn hvu
  have ho₀ : Ω.OutsideCurFrame ⟨π'.pos, P⟩ := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  have hform := hop ⟨π'.pos, P⟩ ℓ α₀ a τ_p_0 τ_p w hread ho₀ hnvis
    (List.mem_toFinset.mpr ((hH _).mp (List.mem_toFinset.mp ha))) (hP ▸ hp) (hF ▸ hfz) hne
  unfold HasType at hform ⊢
  rw [hwP] at hform
  exact hform.mono (hle.kill (some a))

/-- **The kill-step at the view of a `fks_view_kill_prot` subject kept from a source borrow**
    (P2-K-W since round m278B: no protection gate, so no anchor premise; m277C's
    `Env.FksViewKillProtW_m277C.form_of_keptFrom`). -/
theorem Env.FksViewKillProt.form_of_keptFrom_m193C {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hop : Env.FksViewKillProt D Δ Γ Ω)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω'))
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    {π' : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (ho : Ω'.OutsideCurFrame π')
    (hh : α₀ ∈ Ω'.hidden.toFinset)
    (hah : a ∉ Ω'.hidden.toFinset) (haf : a ∉ Γ.frozen)
    (hk : Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩) :
    HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p := by
  obtain ⟨b, v, v', hsrc, htgt, P, w, hrP, hnP, hwP, -, -⟩ := hk
  change w.toBC = w'.toBC at hwP
  have hread : EnvRead Ω ⟨π'.pos, P⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    .base (by simp [Env.lookup, hsrc]) hrP
  have hnvis : ¬ Ω.VisiblePath ⟨π'.pos, P⟩ := by
    rintro ⟨x, u, hu, hvu⟩
    change Ω.bindings[π'.pos]? = _ at hu
    rw [hsrc] at hu
    cases hu
    rcases hnP with hn | hn
    · cases hn
    · exact hn hvu
  have ho₀ : Ω.OutsideCurFrame ⟨π'.pos, P⟩ := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  have hform := hop ⟨π'.pos, P⟩ ℓ α₀ a τ_p_0 τ_p w hread hnvis ho₀
    (List.mem_toFinset.mpr ((hH _).mp (List.mem_toFinset.mp hh)))
    (fun h => hah (List.mem_toFinset.mpr ((hH _).mpr (List.mem_toFinset.mp h)))) haf
  unfold HasType at hform ⊢
  rw [hwP] at hform
  exact hform.mono (hle.kill (some a))

/-- The residue rows of the kill-step kit at the positions `C` of the retargeted binding `i`
    (the kill-step twin of `Env.PassRows1` / `Env.PassRows2`, for a hidden initial lifetime;
    m193C; the second row gate-free since round m278B, m277C's `Env.PassRowsKSW_m277C`; the third
    row, P2-K-H's, since round m287A, `reports/bc3-wC-m283.md` correction 5). -/
def Env.PassRowsKS_m193C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω' : Env) (i : Nat)
    (C : PathElems → Prop) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    π'.pos = i → C π'.projs → Ω'.OutsideCurFrame π' →
    EnvRead Ω' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
    (α₀ ∈ Ω'.hidden.toFinset → ¬ Ω'.InsideFoldedHidingChain π' α₀ → α₀ ∈ Env.prot Γ Ω' →
      α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω' →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p) ∧
    (α₀ ∈ Ω'.hidden.toFinset → a ∉ Ω'.hidden.toFinset → a ∉ Γ.frozen →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p) ∧
    (a ∈ Ω'.hidden.toFinset → a ∈ Env.prot Γ Ω' → a ∉ Env.frz Γ Ω' → a ≠ α₀ →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p)

/-- **`Env.SimKitKS` across a rewrite of one binding `i`, the borrows of `i` off `C` kept**
    (m193C's `Env.RetargetFacts.simKitKS_kept_m193C`, stated on the facts of `Env.RetargetFacts`
    it reads): a borrow of another binding is kept from itself, one of `i` off `C` by `hkept`,
    one at `C` is the row `hresK`. -/
theorem Env.SimKitKS.of_keptOne_m197A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hA : Ω'.anchors = Ω.anchors) (hHid : Ω'.hidden = Ω.hidden)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    {i : Nat} (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?) (C : PathElems → Prop)
    (hkept : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), π'.pos = i → ¬ C π'.projs →
      Ω'.OutsideCurFrame π' → EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ¬ Ω'.VisiblePath π' → Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩)
    (hresK : Env.PassRowsKS_m193C D Δ Γ Ω' i C) :
    Env.SimKitKS D Δ Γ [] Ω' := by
  have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [hHid]
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [hW]
    exact BC.Ctx.Le.refl _
  have hopK : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
  have hfvK : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
  have hopH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH
  /- a borrow of another binding is kept from itself -/
  have hother : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), π'.pos ≠ i →
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ := by
    intro π' ℓ α₀ α τ_p_0 τ_p w' hne hr hnv
    obtain ⟨b, u, hb, hru⟩ := EnvRead.iff_bindings.mp hr
    have hb₀ : Ω.bindings[π'.pos]? = some (b, u) := (hrest _ hne) ▸ hb
    refine ⟨b, u, u, hb₀, hb, π'.projs, w', hru, ?_, rfl, fun _ ha => ha, fun hn => ?_⟩
    · cases b with
      | anon => exact .inl rfl
      | named x => exact .inr fun hv => hnv ⟨x, u, hb, hv⟩
    · obtain ⟨x, v₀, h₀, hal⟩ := Env.insideFoldedNotHiding_iff_along.mp hn
      rw [hb, Option.some.injEq, Prod.mk.injEq] at h₀
      obtain ⟨-, rfl⟩ := h₀
      exact .inr hal
  have hkeptAll : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), ¬ (π'.pos = i ∧ C π'.projs) →
      Ω'.OutsideCurFrame π' → EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ¬ Ω'.VisiblePath π' → Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ := by
    intro π' ℓ α₀ α τ_p_0 τ_p w' hn ho hr hnv
    by_cases hpi : π'.pos = i
    · exact hkept π' ℓ α₀ α τ_p_0 τ_p w' hpi (fun hC => hn ⟨hpi, hC⟩) ho hr hnv
    · exact hother π' ℓ α₀ α τ_p_0 τ_p w' hpi hr hnv
  refine ⟨?_, ?_, ?_⟩
  · rw [Env.consAnonList_nil]
    intro π' ℓ α₀ a τ_p_0 τ_p w' hr hex ho hnv hh hp hfz
    by_cases hC : π'.pos = i ∧ C π'.projs
    · exact (hresK π' ℓ α₀ a τ_p_0 τ_p w' hC.left hC.right ho hr hnv).left hh hex hp hfz
    · exact hopK.form_of_keptFrom_m193C hH hA hle hcur hex ho hh hp hfz
        (hkeptAll π' ℓ α₀ (some a) τ_p_0 τ_p w' hC ho hr hnv)
  · rw [Env.consAnonList_nil]
    intro π' ℓ α₀ a τ_p_0 τ_p w' hr hnv ho hh hah haf
    by_cases hC : π'.pos = i ∧ C π'.projs
    · exact (hresK π' ℓ α₀ a τ_p_0 τ_p w' hC.left hC.right ho hr hnv).2.1 hh hah haf
    · exact hfvK.form_of_keptFrom_m193C hH hle hcur ho hh hah haf
        (hkeptAll π' ℓ α₀ (some a) τ_p_0 τ_p w' hC ho hr hnv)
  · rw [Env.consAnonList_nil]
    intro π' ℓ α₀ a τ_p_0 τ_p w' hr ho hnv ha hp hfz hne
    by_cases hC : π'.pos = i ∧ C π'.projs
    · exact (hresK π' ℓ α₀ a τ_p_0 τ_p w' hC.left hC.right ho hr hnv).2.2 ha hp hfz hne
    · exact hopH.form_of_keptFrom_m287A hH hA hle hcur ho ha hp hfz hne
        (hkeptAll π' ℓ α₀ (some a) τ_p_0 τ_p w' hC ho hr hnv)

/-- A `⊥`-wrap is a spine-cutting node with no landing subject of its own. -/
theorem Value.botWrap_cut_m193C {c : Value} {τ : BC.Ty} :
    (∀ e Y, ¬ (Value.bot (some c) τ).FoldedSpineAlong (e :: Y)) ∧
      (∀ a, ¬ (Value.bot (some c) τ).LandSubjectAt [] a) ∧ ¬ (Value.bot (some c) τ).HoldsLiveRes ∧
      ∀ ℓ α₀ α τ_p_0 τ_p w, Value.bot (some c) τ ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  refine ⟨fun e Y hs => ?_, fun a hx => ?_, id, fun _ _ _ _ _ _ h => by cases h⟩
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  · rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
    · cases h
    · cases h
    · cases h
    · simp [Value.SoftNode] at h

/-- A dead-right mutable-borrow wrap is a spine-cutting node with no landing subject of its own. -/
theorem Value.deadRightMB_cut_m193C {β : Option Lifetime} {t₁ t₂ t₃ t₄ : BC.Ty} {v : Value} :
    (∀ e Y, ¬ (Value.deadMutBorrow β t₁ t₂ t₃ t₄ (some v)).FoldedSpineAlong (e :: Y)) ∧
      (∀ a, ¬ (Value.deadMutBorrow β t₁ t₂ t₃ t₄ (some v)).LandSubjectAt [] a) ∧
      ¬ (Value.deadMutBorrow β t₁ t₂ t₃ t₄ (some v)).HoldsLiveRes ∧
      ∀ ℓ α₀ α τ_p_0 τ_p w,
        Value.deadMutBorrow β t₁ t₂ t₃ t₄ (some v) ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  refine ⟨fun e Y hs => ?_, fun a hx => ?_, id, fun _ _ _ _ _ _ h => by cases h⟩
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  · rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
    · cases h
    · cases h
    · cases h
    · simp [Value.SoftNode] at h

/-- **Both stored landing clauses across a `⊥`-wrap at any place of any binding** (no row;
    m193C). -/
theorem Env.SimInvariant.outerLanding_botWrap_m193C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    {π : Path} {c : Value} {τ : BC.Ty} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hr : EnvRead Ω π c)
    (hw : EnvWrite Ω π (.bot (some c) τ) Ω₁)
    (hH : ∀ a, a ∈ Ω₁.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω₁) ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω₁) :=
  hinv.outerCut_m98I hr hw Value.botWrap_cut_m193C.left Value.botWrap_cut_m193C.right.left
    Value.botWrap_cut_m193C.right.right.left Value.botWrap_cut_m193C.right.right.right hH hA

/-- **Both stored landing clauses across a dead-right wrap of a mutable borrow** at any place of
    any binding (no row; m193C). -/
theorem Env.SimInvariant.outerLanding_deadRightMB_m193C {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} {π : Path} {old v : Value} {β : Option Lifetime} {t₁ t₂ t₃ t₄ : BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π (.deadMutBorrow β t₁ t₂ t₃ t₄ (some v)) Ω₁)
    (hH : ∀ a, a ∈ Ω₁.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω₁) ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω₁) :=
  hinv.outerCut_m98I hr hw Value.deadRightMB_cut_m193C.left Value.deadRightMB_cut_m193C.right.left
    Value.deadRightMB_cut_m193C.right.right.left Value.deadRightMB_cut_m193C.right.right.right hH hA

end BorrowCheck.LLBCA

end
