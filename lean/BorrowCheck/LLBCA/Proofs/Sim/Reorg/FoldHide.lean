module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **(a) Policy P's pins before a hide.** Before Reorg-Fold hides `γ⃗`, every visible dead
    mutable borrow of the current frame whose initial lifetime is in `γ⃗` is pinned
    (Reorg-PinDeadMutableBorrow, premise from BC's `endable(Γ, Ω)`, dead clause `τ_c ≤ τ_p`);
    the pins keep `sim_inv` and the BC view. (`init_lfts` after the fold, (b), follows in
    `fold_hide_sim` from `Env.initLfts_avoid`.) -/
theorem fold_hide_pins {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {σ : SymbolId → SymbolId} {γs : List Lifetime} (hinjective : Function.Injective σ)
    (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Endable D Δ.toBC Γ (Ω.toBCWithSymbols σ)) :
    ∃ Ω₁, Reorg D Δ (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁ ∧
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      Env.DeadVisiblePinned γs Ω₁ := by
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons Ω ▸ hinv.core.wellFormedAndLive
  exact fold_hide_pins_aux hh _ Ω rfl hinv
    (Env.endable_toBC_of_withSymbols hinjective hwf.declsWf
      (fun q hq => ((hwf.bindingsWf q hq).weak hwf.declsWf).toBCWF) hend)

/-- **(c), the newly subject borrows.** The mutable borrows of `Ω'` that the hide makes subject
    to `frozen_kill_steps` without a transport from `Ω₁`: those inside the new folded value, and
    those of the current frame, outside it, whose initial lifetime is one of the hidden `γ⃗`. -/
theorem fold_hide_frozenKillSteps_new {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω₁ : Env} {σ : SymbolId → SymbolId} {γs : List Lifetime} (hh : HideCtx Γ γs)
    (hinv₁ : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁)
    (hend₁ : BC.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbols σ))
    (hdvp : Env.DeadVisiblePinned γs Ω₁)
    {π : Path} {T : String} {n : Nat} {τs τs' : List BC.Value}
    {αs' : List (Option Lifetime)} {υs : List Value} {Ω' : Env}
    (hfv : FoldValue D Δ (hideBase Γ γs) none γs (.adt T n true none τs υs [] none false)
      (.adt T n false (some αs') τs' υs γs none false))
    (hrπ : EnvRead Ω₁ π (.adt T n true none τs υs [] none false))
    (hw : EnvWrite Ω₁ π (.adt T n false (some αs') τs' υs γs none false) Ω')
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω₁.hidden ∨ a ∈ γs) (hvisπ : Ω₁.VisiblePath π)
    (hcurπ : ¬ Ω₁.OutsideCurFrame π) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : EnvRead Ω' π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ Ω'.VisiblePath π_b)
    (hcond : α₀ ∈ Ω'.hidden ∨ (Ω'.OutsideCurFrame π_b ∧ α₀ ∉ (Γ.killSet γs.toFinset).frozen))
    (hfold : α = none ∨ ¬ Ω'.InsideFoldedHiding π_b α₀)
    (hnew : (∃ S : PathElems, π_b = π ++ S) ∨
      (α₀ ∈ γs ∧ α₀ ∉ Ω₁.hidden ∧ ¬ Ω₁.OutsideCurFrame π_b)) :
    (α = none ∨ Ω'.InsideFoldedNotHiding π_b α₀ →
      HasType D Δ ((Γ.killSet γs.toFinset).extend Ω'.hidden []) ∅ w τ_p) ∧
    (α ≠ none →
      HasType D Δ (((Γ.killSet γs.toFinset).extend Ω'.hidden []).kill (some α₀)) ∅ w τ_p) := by
  have hextK : (Γ.killSet γs.toFinset).extend Ω'.hidden [] =
      (hideBase Γ γs).extend Ω₁.hidden [] := hh.kill_extend hmemH
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₁ :=
    hcons ▸ hinv₁.core.wellFormedAndLive
  have hanon₁ : Env.AnonDroppable D Δ ((hideBase Γ γs).extend Ω₁.hidden []) Ω₁ :=
    hcons ▸ hinv₁.core.anonDroppable
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  -- the borrow is inside the new folded value, or at a path disjoint from it, where it is
  -- read before the fold
  have hcases : (∃ k S υ, π_b = π ++ (.field k :: S) ∧ υs[k]? = some υ ∧
        Read υ S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∨
      (Path.Disjoint π π_b ∧ EnvRead Ω₁ π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) := by
    rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, hS, hRS⟩ | ⟨S, hπ, -, -⟩
    · exact .inr ⟨hd, hr₀⟩
    · cases S with
      | nil => cases Read.det hRS (.base rfl rfl)
      | cons e S =>
          obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hRS
          cases e with
          | field k => exact .inl ⟨k, S, c, hS, by simpa [Value.childAt] using hc, hcS⟩
          | _ => simp [Value.childAt] at hc
    · have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvisπ
      rw [hπ] at hvis'
      exact absurd ((hr.visiblePath_append S).mp hvis').1 hnv
  -- before the fold, it is read at the same path, with the same visibility up to folded values
  have hr₁ : EnvRead Ω₁ π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (Ω'.VisiblePathUpToFolded π_b → Ω₁.VisiblePathUpToFolded π_b) := by
    rcases hcases with ⟨k, S, υ, rfl, hk, hυS⟩ | ⟨hd, hr₀⟩
    · have hc₁ : (Value.adt T n true none τs υs [] none false).childAt (.field k) = some υ := by
        simpa [Value.childAt] using hk
      refine ⟨?_, fun hv => ?_⟩
      · cases hrπ with
        | base hl hrd => exact .base hl (Read.append hrd (Read.cons_iff.mpr ⟨υ, hc₁, hυS⟩))
      · obtain ⟨hvπ, hvS⟩ := (hw.visiblePathUpToFolded_append (.field k :: S)).mp hv
        refine (hrπ.visiblePathUpToFolded_append (.field k :: S)).mpr ⟨hvπ, ?_⟩
        simpa [Value.VisibleAlongUpToFolded] using hvS
    · have hqext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) := fun e S he =>
        hd.1 ⟨by rw [he]; rfl, by
          rw [he]
          exact List.prefix_append _ _⟩
      exact ⟨hr₀, (hw.visiblePathUpToFolded_iff π_b hqext).mp⟩
  -- the borrow lies in the current frame, so its initial lifetime is hidden by the fold or
  -- was hidden before
  have hαcase : α₀ ∈ γs ∨ α₀ ∈ Ω₁.hidden := by
    rcases hcond with hc | ⟨ho, -⟩
    · exact ((hmemH α₀).mp hc).symm
    · exfalso
      have hcurb : ¬ Ω₁.OutsideCurFrame π_b := by
        rcases hnew with ⟨S, rfl⟩ | ⟨-, -, h⟩
        · exact hcurπ
        · exact h
      apply hcurb
      unfold Env.OutsideCurFrame at ho ⊢
      rwa [hw.curFrame_bindings_length] at ho
  by_cases hdone : Ω₁.ForgetRoute π_b ∨
      (∃ (k : Nat) (S : PathElems) (υ : Value), π_b = π ++ (PathElem.field k :: S) ∧
        υs[k]? = some υ ∧ υ.VisibleAlong S) ∨ PathElem.var ∈ π_b.projs
  swap
  · /- TODO(selfref): the rows of `reports/bc3-fks-rows.md` not closed below (forgettability
       routes `Env.ForgetRoute`, visible positions of the new folded value, positions below a
       type variable). Remaining: (1) a forgettability route through a folded value with a fold
       anchor `ζ ≠ none`, whose fields are forgettable in `Γ ∪ {η⃗, {ζ ≤ η}}`: the side
       obligation `Γ ∪ {η⃗, {ζ ≤ η}} → Γ ∪ hidden` (r1, r4); (2) borrows in CMB/PMB/activated
       contents, and those at a path visible up to folded values through another folded value:
       the decomposition of `has_type(v_c, τ_c)` and of the W clause of folded values along
       visible paths, with BC `endable(Γ, Ω)` (`hend₁`) giving `C' ≤ P'` at a dead region (r2,
       r3, r6); (3) for a folded value nested in one BC sees, a substitution-monotonicity lemma
       for field types (r3). -/
    sorry
  rcases hdone with hroute | ⟨k, S, υ, rfl, hk, hSv⟩ | hvar
  · -- below a bottom, in a forgettable content, or in an anonymous binding: the kill-step of
    -- Forgettable-MutableBorrow
    have hk := hroute.mutBorrow_kill hwf₁.toWellFormed hanon₁ hr₁.1
    obtain ⟨Α, hwm⟩ := hwf₁.toWellFormed.readValue hr₁.1
    have hle : BC.LftLe ((hideBase Γ γs).extend Ω₁.hidden []) α (some α₀) := hwm.1
    rw [hextK]
    refine ⟨fun h => ?_, fun _ => hk.mono (BC.Ctx.Le.kill_le hle)⟩
    rcases h with rfl | hin
    · exact hk
    · exact absurd (hr₁.2 hin.visiblePathUpToFolded) hroute.not_visiblePathUpToFolded
  · -- at a visible position of the new folded value: a live borrow with `α₀ ∈ γ⃗` is exempt, a
    -- dead one was pinned, and `α₀ ∉ γ⃗` would be a hidden initial lifetime of a named binding
    have hvis₁ : Ω₁.VisiblePath (π ++ (.field k :: S)) :=
      (hrπ.visiblePath_append (.field k :: S)).mpr ⟨hvisπ, by
        simp only [Value.VisibleAlong]
        exact ⟨υ, hk, hSv⟩⟩
    have hcurb : ¬ Ω₁.OutsideCurFrame (π ++ (.field k :: S)) := hcurπ
    exfalso
    by_cases hγ : α₀ ∈ γs
    · cases α with
      | none => exact hdvp _ ℓ α₀ τ_p_0 τ_p w hr₁.1 hvis₁ hcurb hγ
      | some a =>
          rcases hfold with hα | hfold
          · cases hα
          · exact hfold ⟨π, .field k, S, T, n, some αs', τs', υs, γs, none, false, rfl, rfl,
              hw.read_written, hγ⟩
    · have hh₁ : α₀ ∈ Ω₁.hidden := by
        rcases hcond with hc | ⟨ho, -⟩
        · rcases (hmemH α₀).mp hc with hc | hc
          · exact hc
          · exact absurd hc hγ
        · exfalso
          apply hcurb
          unfold Env.OutsideCurFrame at ho ⊢
          rwa [hw.curFrame_bindings_length] at ho
      obtain ⟨x, root, hget, hvroot⟩ := hvis₁
      change Ω₁.bindings[π.pos]? = _ at hget
      have hl : Ω₁.lookup π.pos = some root := by simp [Env.lookup, hget]
      have hrd : Read root (π.projs ++ .field k :: S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        cases hr₁.1 with
        | base hl' hrd =>
            change Ω₁.lookup π.pos = _ at hl'
            rw [hl] at hl'
            cases hl'
            exact hrd
      have hpin : Ω₁.hidden.toFinset ∩ root.initLfts = ∅ :=
        hcons ▸ hinv₁.hiddenPinned x root (by
          rw [hcons]
          exact List.mem_of_getElem? hget)
      have hmem : α₀ ∈ Ω₁.hidden.toFinset ∩ root.initLfts :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh₁, Read.mutBorrow_initLft hrd hvroot⟩
      rw [hpin] at hmem
      simp at hmem
  · -- below a type variable: the value there is frozen, but neither a lifetime to hide nor a
    -- hidden one is frozen
    exfalso
    have hfr : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).Frozen (hideBase Γ γs) :=
      hwf₁.toWellFormed.envRead_frozen_of_underVar hr₁.1 hvar
    have hα₀ : α₀ ∈ (hideBase Γ γs).frozen := hfr.1
    rcases hαcase with hγ | hh₁
    · have hm : α₀ ∈ γs.toFinset ∩ Γ.frozen :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hh.base_frozen ▸ hα₀⟩
      rw [hh.notFrozen] at hm
      simp at hm
    · have hm : α₀ ∈ Ω₁.hidden.toFinset ∩ (hideBase Γ γs).lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh₁, BC.LftCtx.live_sub_lifetimes _ α₀
          ((hideBase Γ γs).frozenLive hα₀)⟩
      rw [(hcons ▸ hinv₁.hiddenWf : Env.HiddenWf (hideBase Γ γs) Ω₁).2.1] at hm
      simp at hm

/-- **(c) `frozen_kill_steps` after the fold**, in `kill(Γ, γ⃗)`, for an environment where the
    pins of policy P have been applied. Borrows strictly above the fold path are visible; those
    disjoint from it that were subject in `Ω₁` are transported (the context is unchanged,
    `HideCtx.kill_extend`); the others are newly subject (`fold_hide_frozenKillSteps_new`). -/
theorem fold_hide_frozenKillSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₁ : Env}
    {σ : SymbolId → SymbolId} {γs : List Lifetime} (hh : HideCtx Γ γs)
    (hinv₁ : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁)
    (hend₁ : BC.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbols σ))
    (hdvp : Env.DeadVisiblePinned γs Ω₁)
    {π : Path} {T : String} {n : Nat} {τs τs' : List BC.Value}
    {αs' : List (Option Lifetime)} {υs : List Value} {Ω' : Env}
    (hfv : FoldValue D Δ (hideBase Γ γs) none γs (.adt T n true none τs υs [] none false)
      (.adt T n false (some αs') τs' υs γs none false))
    (hrπ : EnvRead Ω₁ π (.adt T n true none τs υs [] none false))
    (hw : EnvWrite Ω₁ π (.adt T n false (some αs') τs' υs γs none false) Ω')
    (hcurπ : ¬ Ω₁.OutsideCurFrame π)
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω₁.hidden ∨ a ∈ γs) (hvisπ : Ω₁.VisiblePath π) :
    Env.FrozenKillSteps D Δ (Γ.killSet γs.toFinset) Ω' := by
  have hextK : (Γ.killSet γs.toFinset).extend Ω'.hidden [] =
      (hideBase Γ γs).extend Ω₁.hidden [] := hh.kill_extend hmemH
  have hf : Env.FrozenKillSteps D Δ (hideBase Γ γs) Ω₁ := hinv₁.frozenKillSteps.1
  have hfrz : (Γ.killSet γs.toFinset).frozen = (hideBase Γ γs).frozen := by
    rw [hh.kill_frozen, hh.base_frozen]
  have hlen := hw.curFrame_bindings_length
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvisπ
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
  rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, hS, -⟩ | ⟨S, hπ, -, -, -, -⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) := fun e S he =>
      hd.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    have hout : Ω'.OutsideCurFrame π_b ↔ Ω₁.OutsideCurFrame π_b := by
      unfold Env.OutsideCurFrame
      rw [hlen]
    by_cases hsub : α₀ ∈ Ω₁.hidden ∨ (Ω₁.OutsideCurFrame π_b ∧ α₀ ∉ (hideBase Γ γs).frozen)
    · obtain ⟨hn, hs⟩ := hf π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr₀,
        fun hv => hnv ((hw.visiblePath_iff π_b hqext).mpr hv), hsub,
        hfold.imp_right fun hn' hi => hn' (hi.write_disjoint hw hvisπ hd)⟩
      rw [hextK]
      exact ⟨fun hα => hn (hα.imp_right (hw.insideFoldedNotHiding_iff π_b hqext).mp), hs⟩
    · have hα₀ : α₀ ∈ γs ∧ α₀ ∉ Ω₁.hidden ∧ ¬ Ω₁.OutsideCurFrame π_b := by
        simp only [not_or, not_and, not_not] at hsub
        obtain ⟨hnh, hfr⟩ := hsub
        have hγ : α₀ ∈ γs → ¬ Ω₁.OutsideCurFrame π_b := fun hγ ho =>
          (Finset.eq_empty_iff_forall_notMem.mp hh.notFrozen α₀)
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ,
              (hh.base_frozen ▸ hfr ho)⟩)
        rcases hcond with hc | ⟨ho, hnf⟩
        · rcases (hmemH α₀).mp hc with hc | hc
          · exact absurd hc hnh
          · exact ⟨hc, hnh, hγ hc⟩
        · exact absurd (hfrz ▸ hfr ((hout.mp ho))) hnf
      exact fold_hide_frozenKillSteps_new hh hinv₁ hend₁ hdvp hfv hrπ hw hmemH hvisπ hcurπ hr hnv hcond
        hfold (Or.inr hα₀)
  · exact fold_hide_frozenKillSteps_new hh hinv₁ hend₁ hdvp hfv hrπ hw hmemH hvisπ hcurπ hr hnv hcond
      hfold (Or.inl ⟨S, hS⟩)
  · rw [hπ] at hvis'
    exact absurd ((hr.visiblePath_append S).mp hvis').1 hnv

/-- **Reorg-Fold hiding `γ⃗ ≠ []`, from the base context `Γ₀ = hideBase(Γ, γ⃗)`.** The caller
    has already moved the invariant from `Γ` to the equivalent `Γ₀` (Reorg-Equiv), whose
    killing of `γ⃗` is BC's `kill(Γ, γ⃗)` (`HideCtx.base_kill`): policy P's pins
    (`fold_hide_pins`), the transfer of BC's fold to LLBCα (`fold_transfer`), and LLBCα
    Reorg-Fold with the move of `sim_inv` to `kill(Γ, γ⃗)` (`fold_hide_sim`). -/
theorem reorganization_fold_hide_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {σ : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path} {τ τ' : BC.Value}
    {γs : List Lifetime}
    (hinjective : Function.Injective σ) (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols σ) p .mut τ π)
    (hfold : BC.Fold D Δ.toBC Γ γs τ τ')
    (hend : BC.Endable D Δ.toBC Γ (Ω.toBCWithSymbols σ))
    (hwrite : BC.EnvWrite (Ω.toBCWithSymbols σ) π τ' Ω_r')
    (hvalid : BC.Env.AllValidLifetimes (Γ.killSet γs.toFinset) Ω_r') :
    ∃ Ω', Reorg D Δ (hideBase Γ γs) Ω (Γ.killSet γs.toFinset) Ω' ∧
      Env.SimInvariant D Δ (Γ.killSet γs.toFinset) [] Ω' ∧
      (∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
        Ω'.toBCWithSymbols σ' = Ω_r') := by
  obtain ⟨Ω₁, hr₁, hinv₁, hto₁, hdvp⟩ := fold_hide_pins hinjective hh hinv hend
  have hend₁ : BC.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbols σ) := by
    simpa only [Env.toBCWithSymbols, hto₁] using hend
  have hσ₁ : Ω₁.toBCWithSymbols σ = Ω.toBCWithSymbols σ := by
    simp only [Env.toBCWithSymbols, hto₁]
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω₁.symbols
  have hη₁ : Ω₁.toBCWithSymbols η = Ω.toBCWithSymbols σ :=
    (Ω₁.toBCWithSymbols_congr_of_symbols hη).trans hσ₁
  rw [← hη₁] at hacc hwrite
  obtain ⟨π_l, T, n, τs, τs', αs', υs, Ω', hpl, hm, hu, hn, hfv, hw, hυv, hτ'v, hτs', hres⟩ :=
    fold_transfer η hh hinv₁ hacc hfold hwrite hvalid
  have hviews : ∀ x w, (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ w.toBC.lifetimes, a ∉ γs := by
    intro x w hm' a ha hγ
    have hmem : (x, w.toBC.substSymbols η) ∈ Ω_r'.bindings := by
      rw [← hres]
      simp only [Env.toBCWithSymbols, Env.toBC, BC.Env.substSymbols, bindingsToBC]
      exact List.mem_map.mpr ⟨(x, w.toBC), List.mem_filterMap.mpr ⟨_, hm', rfl⟩, rfl⟩
    have hv := (allValidLifetimes_substSymbols _ _ _).mp (hvalid _ hmem)
    exact hh.not_live_kill hγ (BC.Value.lifetimes_allLive hv a ha)
  have hrπ : EnvRead Ω₁ π_l (.adt T n true none τs υs [] none false) := by
    cases hpl with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  have hcurπ : ¬ Ω₁.OutsideCurFrame π_l := by
    have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
    have hpos := hpl.findVarPos_of_closed (hcons ▸ hinv₁.closedCycles)
    obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hpos
    unfold Env.OutsideCurFrame
    omega
  have hfks := fold_hide_frozenKillSteps hh hinv₁ hend₁ hdvp hfv hrπ hw hcurπ
  obtain ⟨hr₂, hinv₂⟩ := fold_hide_sim hh hinv₁ hpl hm hu hn hfv hw hυv hτ'v hτs' hviews hdvp
    hfks
  exact ⟨Ω', hr₁.trans hr₂, hinv₂, η, η.injective, hres⟩

end BorrowCheck.LLBCA
