module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact93
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact107Pre
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EstBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenG7
public import BorrowCheck.LLBCA.Proofs.Sim.Overwritable
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCoverHctx
public import BorrowCheck.LLBCA.Proofs.Sim.Call.FnPtrCollapseHctx
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

/-!
# The open entry of P2-K-W's Unfold producer is a theorem (round m278B)

Port of investigator m279I's kernel-checked scratch (`Tests/M279IRevealScratch.lean` of tree `int`,
`reports/bc3-wI-m279.md` cp. 2), sections 1–5. At the plain unfold of `U` (anchor `∅`, hidden list
`γ⃗`, current frame), an outer member `M = MB(ℓ, α₀, some a, …)` with `a ∈ γ⃗` inside a fold `F_x`
hiding `x ∈ {α₀} ∪ chain(α₀)` (the exemption of F‴ₕ, `Env.UnfoldRevealOpen_m274I`) has its
kill-step at its view:
1. `a` is the bottom of `α₀`'s anchor chain (its fold `U` is unanchored), so `x` lies strictly
   above it and `F_x` is ANCHORED (`unfoldReveal_anchored_m279I`; backward determinism of the
   chain, `transGen_det_m279I`, and positional uniqueness of hidden lifetimes,
   `Env.hidden_pos_unique_m279I`);
2. an anchored fold lies below a bottom (`hidden_wf`'s `anchors_hidden`), so `M`'s path crosses a
   forgettable blocker (`Value.forgetBlockedAlong_of_bot_mem_m279I`);
3. below a forgettable blocker the kill-step at the view is LLBCα forgettability
   (`Forgettable.killStep_or_pinnedAnchored`, the m93B descent), its two residues excluded by
   `var_frozen` and `pmb_anchors_hidden` + valid lifetimes (`Env.killStep_forgetBlocked_m279I`).
The producer `unfold_fksViewKillProtW_m279I` (`Reorg/Unfold.lean`) reads it; no row.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m278B; m274I's scratch `Tests/M274IG4Scratch.lean`): **the open entry of the
    Unfold producer of P2-K-W** (`Env.FksViewKillProt`), at the source `Ω` of a plain unfold
    revealing `γ⃗`: an outer member whose view `a` is revealed by the unfold (`a ∈ γ⃗`), whose
    hidden initial lifetime `α₀` is not revealed and not protected, and which lies inside a fold
    of the source hiding `α₀` or a lifetime of its anchor chain (the exemption of F‴ₕ, which
    covers the revealed views off those folds: `Env.unfold_g4Src_m274I`), has its kill-step at
    `a`. A theorem at the unfold's source (`Env.unfoldRevealOpen_m279I`). -/
def Env.UnfoldRevealOpen_m274I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (γs : List Lifetime) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∈ Ω.hidden → α₀ ∉ γs → a ∈ γs → α₀ ∉ Env.prot Γ Ω →
    Ω.InsideFoldedHidingChain π_b α₀ →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-! ### 1. Chains are backward deterministic -/

/-- Two paths of a backward-deterministic relation ending at the same point are nested. -/
theorem transGen_det_m279I {α : Type} {R : α → α → Prop}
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

/-- The last step of a chain path into `η` is an anchor pair `(ζ, η)`: `η` is hidden by an
    anchored fold. -/
theorem Env.chainStep_fold_m279I {Ω : Env} {ζ η : Lifetime} (h : Env.ChainStep Ω ζ η) :
    ∃ ηs, (ηs, some ζ) ∈ Ω.folds ∧ η ∈ ηs :=
  Env.mem_anchors.mp h.1

/-! ### 2. Hidden lifetimes are positionally unique -/

/-- **A hidden lifetime lies in a single binding** (`hidden_wf`: the hidden list of `Ω` has no
    duplicate). -/
theorem Env.hidden_pos_unique_m279I {Ω : Env} (hnd : Ω.hidden.Nodup) {i j : Nat}
    {bi bj : Binder} {vi vj : Value} (hi : Ω.bindings[i]? = some (bi, vi))
    (hj : Ω.bindings[j]? = some (bj, vj)) {a : Lifetime} (hai : a ∈ vi.hidden)
    (haj : a ∈ vj.hidden) : i = j := by
  unfold Env.hidden at hnd
  rw [List.nodup_flatMap] at hnd
  obtain ⟨-, hpw⟩ := hnd
  obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.mp hj
  by_contra hij
  have key : ∀ {k l : Nat} (hk : k < Ω.bindings.length) (hl : l < Ω.bindings.length), k < l →
      List.Disjoint (Ω.bindings[k]).2.hidden (Ω.bindings[l]).2.hidden := by
    intro k l hk hl hkl
    have := List.pairwise_iff_getElem.mp hpw k l hk hl hkl
    simpa [Function.onFun] using this
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have hd := key hil hjl hlt
    rw [hie, hje] at hd
    exact hd hai haj
  · have hd := key hjl hil hlt
    rw [hie, hje] at hd
    exact hd haj hai

/-- The hidden lifetimes of a folded value read in a binding are hidden lifetimes of the
    binding. -/
theorem Read.adt_hidden_m279I {v : Value} {P : PathElems} {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hr : Read v P (.adt T n cons αs τs υs ηs ζ φ))
    {a : Lifetime} (ha : a ∈ ηs) : a ∈ v.hidden :=
  hr.hidden_subset a (by simp [Value.hidden, ha])

/-! ### 3. Anchored folds sit below a forgettable blocker -/

/-- The only `.bot` children are the retained values of forgettable blockers. -/
theorem Value.isForgetBlocker_of_childAt_bot_m279I {u c : Value}
    (h : u.childAt .bot = some c) : u.IsForgetBlocker := by
  cases u with
  | bot o τ =>
      cases o with
      | none => simp [Value.childAt] at h
      | some _ => simp [Value.IsForgetBlocker]
  | deadMutBorrow a p0 p c0 c1 o =>
      cases o with
      | none => simp [Value.childAt] at h
      | some _ => simp [Value.IsForgetBlocker]
  | deadShrBorrow a t0 t o =>
      cases o with
      | none => simp [Value.childAt] at h
      | some _ => simp [Value.IsForgetBlocker]
  | _ => simp [Value.childAt] at h

/-- **A path through a `.bot` edge crosses a forgettable blocker.** -/
theorem Value.forgetBlockedAlong_of_bot_mem_m279I {v x : Value} {P : PathElems}
    (hr : Read v P x) (hb : PathElem.bot ∈ P) : v.ForgetBlockedAlong P := by
  obtain ⟨Q, R, rfl⟩ := List.append_of_mem hb
  obtain ⟨u, hu, huR⟩ := Read.split hr
  obtain ⟨c, huc, -⟩ := Read.cons_iff.mp huR
  exact ⟨Q, .bot, R, u, rfl, hu, Value.isForgetBlocker_of_childAt_bot_m279I huc⟩

/-- **An anchored fold of a binding lies below a bottom** (`hidden_wf`, `anchors_hidden`). -/
theorem Env.HiddenWf.bot_mem_of_anchored_m279I {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {b : Binder} {v : Value} (hm : (b, v) ∈ Ω.bindings)
    {P : PathElems} {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {z : Lifetime} {φ : Bool}
    (hr : Read v P (.adt T n cons αs τs υs ηs (some z) φ)) : PathElem.bot ∈ P := by
  by_contra hP
  have h := hr.anchorsHidden hP (hhw.2.2.2 b v hm)
  simp [Value.AnchorsHidden] at h

/-! ### 4. Below a forgettable blocker: the kill-step at the view, residues excluded -/

/-- **The kill-step at the view below a forgettable blocker, from the stored WF facts alone**
    (`Env.SimInvariant.killStep_forgetContext_m93B`, restated on its primitive hypotheses, its
    two residues excluded): a mutable borrow of a binding whose path crosses a forgettable
    blocker, with a hidden initial lifetime, has its kill-step at its view in `Γ^Ω`. -/
theorem Env.killStep_forgetBlocked_view_m279I {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hac : Env.AnchorsContained Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {pos : Nat} {b : Binder} {v : Value}
    (hget : Ω.bindings[pos]? = some (b, v)) {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : α₀ ∈ Ω.hidden ∨ ∃ a, α = some a ∧ a ∈ Ω.hidden)
    (hblk : v.ForgetBlockedAlong P) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p := by
  have hD : D.WellFormed := hwf.declsWf
  have hwf' := hwf.mono_allowDead
  have hmem : (b, v) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfv : v.WellFormed D Δ (Env.hctx Γ Ω) ∅ true := hwf'.bindingsWf _ hmem
  have hlv : ∀ η ∈ v.hidden, η ∈ (Env.hctx Γ Ω).live := fun η hη => by
    rw [Env.hctx_live]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨(b, v), hmem, hη⟩))
  have hcv : v.AnchorsContained (Env.hctx Γ Ω) := hac b v hmem
  have hacl : v.AnchorClosed (Env.hctx Γ Ω) := Env.anchorClosed_of_mem (Γ := Γ) hmem
  have hres : ¬ Value.ForgetResidueAt_m93B (Env.hctx Γ Ω) v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    rintro ⟨Q, e, R, y, d, -, hy, hyd, hdR, hvar | hpin⟩
    · obtain ⟨name, rfl⟩ := hvar
      have hfr : d.Frozen Γ := by
        have hvd : Read v Q (.var name d) := hy
        exact hvf (b, v) hmem hvd
      have hMf := Value.Frozen.read hfr hdR
      rcases hh with hh | ⟨a, rfl, ha⟩
      · exact hhw.not_live α₀ hh (Γ.frozenLive hMf.1)
      · exact hhw.not_live a ha (Γ.frozenLive hMf.2.1)
    · have hpv : Value.PmbAnchorsHidden (Env.hctx Γ Ω) v :=
        Env.pmbAnchorsHidden_iff.mp hpmb b v hmem
      have hval : v.AllValidLifetimes (Env.hctx Γ Ω) :=
        hwf.allLive_read_hctx (π := ⟨pos, []⟩)
          (EnvRead.iff_bindings.mpr ⟨b, v, hget, .base rfl rfl⟩)
      exact hpv.not_pinnedAnchoredAt hval hpin
  have hforget : ∀ {Q R : PathElems} {c : Value}, Read v Q c →
      (∃ Α inside, Forgettable D Δ (Env.hctx Γ Ω) Α inside c) →
      Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → P = Q ++ R →
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p := by
    intro Q R c hQ hf hR hP
    rcases Forgettable.killStep_or_pinnedAnchored hD hwfv hlv hacl hcv hQ (.inl hf) hR with
      hk | ⟨Q', e, R', y, d, hP', hy, hyd, hdR, hr'⟩
    · exact hk
    · exact absurd ⟨Q', e, R', y, d, hP.trans hP', hy, hyd, hdR, hr'⟩ hres
  obtain ⟨Q, e, R, u, hP, hu, hb⟩ := hblk
  subst hP
  obtain ⟨u', hu', huR⟩ := Read.split hr
  obtain rfl := Read.det hu hu'
  obtain ⟨c, huc, hcR⟩ := Read.cons_iff.mp huR
  obtain ⟨Α', hwfu⟩ := hwfv.read hu hD
  have hQc : Read v (Q ++ [e]) c := hu.append (Read.cons_iff.mpr ⟨c, huc, .base rfl rfl⟩)
  have hP : Q ++ e :: R = (Q ++ [e]) ++ R := by simp
  rcases Value.forgetContext_child_m93B huc (.inl hb) with ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact hforget hQc ⟨_, _, hwfu.2.2.2.2.1⟩ hcR hP
  · exact hforget hQc ⟨_, _, (hwfu.2.2.2.2.2.2.2.1 rfl).2.2⟩ hcR hP
  · exact hforget hQc ⟨_, _, hwfu.2.2.2.2.1⟩ hcR hP
  · exact hforget hQc ⟨_, _, hwfu.1⟩ hcR hP
  · obtain ⟨-, -, -, -, -, -, -, hfc, -⟩ := hwfu
    exact hforget hQc ⟨_, _, hfc⟩ hcR hP
  · obtain ⟨-, -, -, -, hfc, -⟩ := hwfu
    exact hforget hQc ⟨_, _, hfc⟩ hcR hP

theorem Env.killStep_forgetBlocked_m279I {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hac : Env.AnchorsContained Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {pos : Nat} {b : Binder} {v : Value}
    (hget : Ω.bindings[pos]? = some (b, v)) {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hh : α₀ ∈ Ω.hidden)
    (hblk : v.ForgetBlockedAlong P) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p :=
  Env.killStep_forgetBlocked_view_m279I hwf hhw hac hvf hpmb hget hr (.inl hh) hblk

/-! ### 5. The open entry -/

/-- **At the reveal, the chain fold of an outer member is anchored**: its hidden lifetime lies
    strictly above the revealed view, the bottom of the chain. -/
theorem unfoldReveal_anchored_m279I {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {π : Path}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hrπ : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hcurπ : ¬ Ω.OutsideCurFrame π) {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (ho : Ω.OutsideCurFrame π_b)
    (hα₀γ : α₀ ∉ γs) (haγ : a ∈ γs) {π_f : Path} {Tf : String} {nf : Nat}
    {αsf : Option AdtHeader} {τsf : List BC.Ty} {υsf : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φf : Bool} (hpos : π_f.pos = π_b.pos)
    (hrf : EnvRead Ω π_f (.adt Tf nf false αsf τsf υsf ηs ζ φf))
    (hmem : α₀ ∈ ηs ∨ ∃ η ∈ ηs, η ∈ Env.chain Ω α₀) :
    ∃ z, ζ = some z := by
  have hnd : Ω.hidden.Nodup := hhw.1
  have hfold : ∀ {ρ : Path} {T' : String} {n' : Nat} {c' : Bool} {αs' : Option AdtHeader}
      {τs' : List BC.Ty} {υs' : List Value} {ηs' : List Lifetime} {ζ' : Option Lifetime}
      {φ' : Bool}, EnvRead Ω ρ (.adt T' n' c' αs' τs' υs' ηs' ζ' φ') → (ηs', ζ') ∈ Ω.folds := by
    intro ρ T' n' c' αs' τs' υs' ηs' ζ' φ' h
    cases h with
    | base hl hrd =>
        obtain ⟨⟨b, root⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
        exact Env.mem_folds_of_mem_bindings (List.mem_of_getElem? hget)
          (Read.folds_subset hrd _ (by simp [Value.folds]))
  have hfU : (γs, none) ∈ Ω.folds := hfold hrπ
  have hfF : (ηs, ζ) ∈ Ω.folds := hfold hrf
  have haH : a ∈ Ω.hidden := by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨(γs, none), hfU, haγ⟩
  -- `a` is on `α₀`'s chain (for `ζ = some z`, done; for `ζ = none`, `α₀` is hidden and unprotected)
  cases ζ with
  | some z => exact ⟨z, rfl⟩
  | none =>
  have hα₀H : α₀ ∈ Ω.hidden := by
    rcases hmem with h | ⟨η, _, hc⟩
    · rw [Env.hidden_eq_folds]
      exact List.mem_flatMap.mpr ⟨(ηs, none), hfF, h⟩
    · cases Env.mem_chain.mp hc with
      | single hst => exact Env.mem_hidden_of_mem_anchors hst.1
      | tail _ hst => exact Env.mem_hidden_of_mem_anchors hst.1
  have hnoAnc : ∀ y ∈ ηs, ∀ u, (u, y) ∉ Ω.anchors := by
    intro y hy u hu
    obtain ⟨ηs', hf', hy'⟩ := Env.mem_anchors.mp hu
    have he := Env.fold_unique hnd hf' hfF hy' hy
    simp at he
  have hunp : α₀ ∉ Env.prot Γ Ω := by
    intro hpr
    obtain ⟨β, hβ, htr⟩ := Env.mem_reach.mp hpr
    obtain ⟨x, hxη, hx⟩ : ∃ x ∈ ηs, Relation.ReflTransGen (Env.ChainStep Ω) x α₀ := by
      rcases hmem with h | ⟨η, hη, hc⟩
      · exact ⟨α₀, h, .refl⟩
      · exact ⟨η, hη, (Env.mem_chain.mp hc).to_reflTransGen⟩
    have hconv : ∀ y, Relation.ReflTransGen (Env.ChainStep Ω) x y →
        Relation.ReflTransGen Ω.AnchorStep x y := fun y h => by
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ⟨hs.1, Env.mem_hidden_of_mem_anchors hs.1⟩
    have hxA : Relation.ReflTransGen Ω.AnchorStep x α₀ := hconv α₀ hx
    have hdetA : ∀ u u' v, Ω.AnchorStep u v → Ω.AnchorStep u' v → u = u' :=
      fun _ _ _ h h' => Env.anchor_unique hnd h.1 h'.1
    rcases transGen_det_m279I hdetA hxA htr with hβx | hxβ
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hβx with rfl | hβx
      · exact hhw.not_live _ (by
          rw [Env.hidden_eq_folds]
          exact List.mem_flatMap.mpr ⟨(ηs, none), hfF, hxη⟩) hβ
      · obtain ⟨u, -, hu⟩ := Relation.TransGen.tail'_iff.mp hβx
        exact hnoAnc x hxη u hu.1
    · obtain ⟨u, -, hu⟩ := Relation.TransGen.tail'_iff.mp hxβ
      exact hhw.not_live β hu.2 hβ
  have hle := hwf.toWellFormed.viewLe_m107B hr
  have hachain : Relation.TransGen (Env.ChainStep Ω) a α₀ := by
    rcases Env.hctx_lftLe_hidden_chain hhw.2.1 hle haH hα₀H hunp with rfl | hab
    · exact absurd haγ hα₀γ
    · exact Env.mem_chain.mp hab
  -- the hidden lifetime `x` of the chain fold
  obtain ⟨x, hxη, hx⟩ : ∃ x ∈ ηs, Relation.ReflTransGen (Env.ChainStep Ω) x α₀ := by
    rcases hmem with h | ⟨η, hη, hc⟩
    · exact ⟨α₀, h, .refl⟩
    · exact ⟨η, hη, (Env.mem_chain.mp hc).to_reflTransGen⟩
  have hdet : ∀ u u' v, Env.ChainStep Ω u v → Env.ChainStep Ω u' v → u = u' :=
    fun _ _ _ h h' => Env.anchor_unique hnd h.1 h'.1
  rcases transGen_det_m279I hdet hx hachain with hax | hxa
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hax with rfl | hax
    · -- `x = a`: then `F_x` and `U` hide `a`, at two different positions
      exfalso
      obtain ⟨bU, vU, hgU, hrU⟩ := EnvRead.iff_bindings.mp hrπ
      obtain ⟨bF, vF, hgF, hrF⟩ := EnvRead.iff_bindings.mp hrf
      have hij := Env.hidden_pos_unique_m279I hnd hgU hgF (Read.adt_hidden_m279I hrU haγ)
        (Read.adt_hidden_m279I hrF hxη)
      unfold Env.OutsideCurFrame at hcurπ ho
      omega
    · obtain ⟨z, -, hz⟩ := Relation.TransGen.tail'_iff.mp hax
      obtain ⟨ηs', hf', hx'⟩ := Env.chainStep_fold_m279I hz
      have he := Env.fold_unique hnd hf' hfF hx' hxη
      exact ⟨z, (Prod.mk.inj he).2.symm⟩
  · -- `x` below `a`: `a` would have an anchor, but its fold `U` has none
    exfalso
    obtain ⟨z, -, hz⟩ := Relation.TransGen.tail'_iff.mp hxa
    obtain ⟨ηs', hf', ha'⟩ := Env.chainStep_fold_m279I hz
    have he := Env.fold_unique hnd hf' hfU ha' haγ
    simp at he

/-- **The open entry of the P2KW round is a theorem** (round m278B, port of m279I's kernel-checked
    scratch; it replaces the temporary row `Env.SimKitOpen.unfoldRevealOpen_m274I` proposed by
    m274I / m277C, which was never added): from the stored WF facts of the
    source of the plain unfold — `WellFormedAndLive`, `hidden_wf`, `anchors_contained`,
    `var_frozen`, `pmb_anchors_hidden` — every one available at `unfold_plain_sim_fit`
    (`hinv.core.core.wellFormedAndLive`, `hinv.core.hiddenWf`, `hinv.core.anchorsContained`,
    `hinv.core.varFrozen`, `hk.pmbAnchorsHidden`). -/
theorem Env.unfoldRevealOpen_m279I {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hac : Env.AnchorsContained Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {π : Path}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hrπ : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hcurπ : ¬ Ω.OutsideCurFrame π) :
    Env.UnfoldRevealOpen_m274I D Δ Γ Ω γs := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr _ ho hh hα₀γ haγ _ hc
  obtain ⟨π_f, e, S, Tf, nf, αsf, τsf, υsf, ηs, ζ, φf, hpos, hprojs, hrf, hmem⟩ := hc
  obtain ⟨z, rfl⟩ := unfoldReveal_anchored_m279I hwf hhw hrπ hcurπ hr ho hα₀γ haγ hpos hrf hmem
  obtain ⟨b, v, hget, hrv⟩ := EnvRead.iff_bindings.mp hr
  obtain ⟨bf, vf, hgetf, hrvf⟩ := EnvRead.iff_bindings.mp hrf
  rw [hpos, hget] at hgetf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hgetf)
  have hbot : PathElem.bot ∈ π_f.projs :=
    hhw.bot_mem_of_anchored_m279I (List.mem_of_getElem? hget) hrvf
  have hbotb : PathElem.bot ∈ π_b.projs := by
    rw [hprojs]
    exact List.mem_append_left _ hbot
  exact Env.killStep_forgetBlocked_m279I hwf hhw hac hvf hpmb hget hrv hh
    (Value.forgetBlockedAlong_of_bot_mem_m279I hrv hbotb)

end BorrowCheck.LLBCA

end
