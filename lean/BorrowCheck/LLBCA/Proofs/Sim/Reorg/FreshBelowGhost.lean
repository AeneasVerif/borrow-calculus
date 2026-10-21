module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.GhostGrow

@[expose] public section

/-!
# The ghost context of `Eval-CallPtr-Body-*` (B18, WP1/WP3)

The simulation of a BC `Eval-CallPtr` step chooses, as the context `Γ₀` of
`Eval-CallPtr-Body-Return`/`-Stop`, the caller's context `Γ` extended by a fresh ghost `γ`
(`Reorg-FreshGhost`) placed below every live lifetime of `Γ` (one `Reorg-AddConstraint` per
live lifetime): `Γ.freshBelowGhost γ`. Its underlying BC context is `Γ.freshBelow γ`; unlike
`LftCtx.freshBelow`, the fresh lifetime is a ghost.

The set of ghosts `G` of the rule is `{γ}` (`doc/Proofs/llbca.typ`, *Function calls*, pointer
calls: outside nested pointer calls; in a nested call the proof may add the enclosing ghosts that
the visible type of the pointer does not mention, which we do not need since `kill(Γ₀, {γ})`
is already `Γ`, see `killSet_freshBelowGhost`).

Inside the step, `γ` is a ghost that is not frozen, so `ghosts_frozen(Γ₀)` fails and the
simulation invariant `Env.SimInvariant` cannot hold at `Γ₀`; the reference uses the weaker
`returned_ghost_min(Γ₀)` there (§ Environments, *Returned ghosts*). `Env.GhostSimInvariant` is
the proof-side invariant carried inside the step: `Env.SimInvariant` with `ghosts_frozen`
replaced by `returned_ghost_min`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

/-- `Γ ∪^ghost {γ}`, with `γ ≤ l` for every lifetime `l` live in `Γ` (proof-layer). -/
def LftCtx.freshBelowGhost (Γ : LftCtx) (γ : Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx.freshBelow γ, ghosts := Γ.ghosts ∪ {γ}
    ghostsLive := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_insert_of_mem (Γ.ghostsLive hx)
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_insert_self _ _
    anchors := Γ.anchors, anchorsFrozen := Γ.anchorsFrozen }

/-- The contexts traversed while placing the ghost `γ` below every lifetime of `S`. -/
noncomputable def LftCtx.freshBelowOnGhost (Γ : LftCtx) (γ : Lifetime) (S : Finset Lifetime) :
    LftCtx :=
  { toLftCtx := Γ.toLftCtx.freshBelowOn γ S, ghosts := Γ.ghosts ∪ {γ}
    ghostsLive := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Γ.ghostsLive hx))
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_insert_self _ _
    anchors := Γ.anchors, anchorsFrozen := Γ.anchorsFrozen }

theorem LftCtx.freshBelowOnGhost_empty (Γ : LftCtx) (γ : Lifetime) :
    Γ.freshBelowOnGhost γ ∅ = Γ.addGhost γ :=
  LftCtx.ext' (BC.LftCtx.freshBelowOn_empty _ _) rfl

theorem LftCtx.freshBelowOnGhost_insert {Γ : LftCtx} {γ l : Lifetime} {S : Finset Lifetime}
    (hl : l ∈ Γ.live) (hS : S ⊆ Γ.live) :
    Γ.freshBelowOnGhost γ (insert l S) =
      (Γ.freshBelowOnGhost γ S).addConstraint ⟨γ, l⟩ (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hl)) :=
  LftCtx.ext' (BC.LftCtx.freshBelowOn_insert hl hS) rfl

theorem LftCtx.freshBelowOnGhost_live (Γ : LftCtx) (γ : Lifetime) :
    Γ.freshBelowOnGhost γ Γ.live = Γ.freshBelowGhost γ :=
  LftCtx.ext' (BC.LftCtx.freshBelowOn_live _ _) rfl

/-- Adding a constraint out of a lifetime `γ` that no stored constraint enters creates no
    ordering from a live lifetime other than `γ`. -/
private theorem lftLe_of_addConstraint_source {N : BC.LftCtx} {γ l : Lifetime}
    (hγl : γ ∈ N.live) (hll : l ∈ N.live)
    (hin : ∀ c ∈ N.constraints, c.longer ≠ γ) {a b : Option Lifetime}
    (h : BC.LftLe (N.addConstraint ⟨γ, l⟩ hγl hll) a b) :
    ∀ x, a = some x → x ∈ N.live → x ≠ γ →
      ∃ y, b = some y ∧ y ≠ γ ∧ BC.LftLe N (some x) (some y) := by
  induction h with
  | refl heq =>
      intro x hx _ hxγ
      exact ⟨x, heq ▸ hx, hxγ, .refl rfl⟩
  | assum hc =>
      intro x hx _ hxγ
      cases hx
      simp only [BC.LftCtx.addConstraint, Finset.mem_insert] at hc
      rcases hc with he | hc
      · cases he
        exact absurd rfl hxγ
      · exact ⟨_, rfl, hin _ hc, .assum hc⟩
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl hxγ
      obtain ⟨y, rfl, hyγ, hxy⟩ := ih₁ x hx hl hxγ
      obtain ⟨y', hy', hyl⟩ := h₁.live_right x hx hl
      cases hy'
      obtain ⟨z, rfl, hzγ, hyz⟩ := ih₂ y rfl hyl hyγ
      exact ⟨z, rfl, hzγ, .trans hxy hyz⟩
  | deadLe hd =>
      intro x hx hl _
      subst hx
      cases hd with
      | mem hn => exact absurd hl hn

/-- **The reorganization before `Eval-CallPtr-Body-*`** (B18, WP1): `Reorg-FreshGhost` for a
    fresh `γ`, then one `Reorg-AddConstraint` `γ ≤ l` per lifetime `l` live in `Γ`. The
    environment is unchanged. -/
theorem reorg_freshBelowGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} {Ω : Env} (hfresh : Γ.fresh γ) :
    Reorg D Δ Γ Ω (Γ.freshBelowGhost γ) Ω := by
  have hstep : ∀ S : Finset Lifetime, S ⊆ Γ.live →
      Reorg D Δ Γ Ω (Γ.freshBelowOnGhost γ S) Ω := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        rw [LftCtx.freshBelowOnGhost_empty]
        exact Reorg.single (DirectReorg.freshGhost hfresh rfl rfl)
    | insert l S _ ih =>
        intro hsub
        have hl : l ∈ Γ.live := hsub (Finset.mem_insert_self _ _)
        have hS : S ⊆ Γ.live := fun x hx => hsub (Finset.mem_insert_of_mem hx)
        have hr := ih hS
        rw [LftCtx.freshBelowOnGhost_insert hl hS]
        have hγ : BC.LftLive (Γ.freshBelowOnGhost γ S) γ := Finset.mem_insert_self _ _
        have hl' : BC.LftLive (Γ.freshBelowOnGhost γ S) l :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _ hl)
        have hin : ∀ c ∈ (Γ.freshBelowOnGhost γ S).constraints, c.longer ≠ γ := by
          intro c hc
          simp only [LftCtx.freshBelowOnGhost, BC.LftCtx.freshBelowOn, Finset.mem_union,
            Finset.mem_image] at hc
          rcases hc with hc | ⟨l', hl'S, rfl⟩
          · exact (hfresh.2.2 c hc).2
          · exact fun he => hfresh.1 (he ▸ hS hl'S)
        have hfrozen : ∀ x ∈ (Γ.freshBelowOnGhost γ S).frozen,
            ∀ y ∈ (Γ.freshBelowOnGhost γ S).frozen,
            BC.LftLe ((Γ.freshBelowOnGhost γ S).addConstraint ⟨γ, l⟩) (some x) (some y) →
            BC.LftLe (Γ.freshBelowOnGhost γ S) (some x) (some y) := by
          intro x hx y _ hxy
          have hxγ : x ≠ γ := fun he => hfresh.2.1 (he ▸ hx)
          obtain ⟨y', hy', _, hle⟩ := lftLe_of_addConstraint_source hγ hl' hin hxy x rfl
            ((Γ.freshBelowOnGhost γ S).frozenLive hx) hxγ
          cases hy'
          exact hle
        exact hr.trans (Reorg.single (DirectReorg.addConstraint hγ hl' hfrozen rfl rfl))
  have h := hstep Γ.live (subset_refl _)
  rwa [LftCtx.freshBelowOnGhost_live] at h

/-- The ghost `γ` is live in `Γ₀`. -/
theorem LftCtx.freshBelowGhost_live_self (Γ : LftCtx) (γ : Lifetime) :
    BC.LftLive (Γ.freshBelowGhost γ) γ :=
  Finset.mem_insert_self _ _

/-- `γ ∈ G = {γ} ⊆ Γ₀.ghosts`. -/
theorem LftCtx.freshBelowGhost_ghosts (Γ : LftCtx) (γ : Lifetime) :
    ({γ} : Finset Lifetime) ⊆ (Γ.freshBelowGhost γ).ghosts :=
  Finset.subset_union_right

/-- `kill(Γ₀, {γ}) = Γ` (the BC contexts). -/
theorem LftCtx.killSet_freshBelowGhost {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    (Γ.freshBelowGhost γ).toLftCtx.killSet {γ} = Γ.toLftCtx :=
  BC.LftCtx.killSet_freshBelow hγ

/-- **The bottom premise of `Eval-CallPtr-Body-*` at `G = {γ}`** (B18, WP3): `γ` is below every
    lifetime live in `kill(Γ₀, {γ})`. -/
theorem LftCtx.freshBelowGhost_below {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    ∀ α, BC.LftLive ((Γ.freshBelowGhost γ).toLftCtx.killSet {γ}) α →
      BC.LftLe (Γ.freshBelowGhost γ) (some γ) (some α) := by
  intro α hα
  rw [LftCtx.killSet_freshBelowGhost hγ] at hα
  exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨α, hα, rfl⟩))

/-- Ending `γ` returns to `Γ`. -/
theorem LftCtx.endLifetimes_freshBelowGhost {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    (Γ.freshBelowGhost γ).endLifetimes {γ} = Γ := by
  have hk := LftCtx.killSet_freshBelowGhost (Γ := Γ) hγ
  refine LftCtx.ext' hk ?_ ?_
  rotate_left
  · change Γ.anchors.filter (fun p => p.1 ∈ ((Γ.freshBelowGhost γ).toLftCtx.killSet {γ}).frozen ∧
      p.2 ∈ ((Γ.freshBelowGhost γ).toLftCtx.killSet {γ}).frozen) = Γ.anchors
    rw [hk]
    exact Finset.filter_true_of_mem fun p hp => Γ.anchorsFrozen p hp
  change (Γ.ghosts ∪ {γ}) ∩ ((Γ.freshBelowGhost γ).toLftCtx.killSet {γ}).live = Γ.ghosts
  rw [hk]
  ext x
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hx | rfl, hl⟩
    · exact hx
    · exact absurd hl hγ
  · intro hx
    exact ⟨Or.inl hx, Γ.ghostsLive hx⟩

/-- `returned_ghost_min(Γ₀)`: the only ghost of `Γ₀` that is not frozen is `γ`, and nothing
    live but `γ` is below it. -/
theorem LftCtx.freshBelowGhost_returnedGhostMin {Γ : LftCtx} {γ : Lifetime}
    (hfresh : Γ.fresh γ) (hgf : Γ.GhostsFrozen) :
    (Γ.freshBelowGhost γ).ReturnedGhostMin := by
  intro g hg x ⟨hx, hle⟩
  obtain ⟨hgG, hgF⟩ := Finset.mem_sdiff.mp hg
  have hgγ : g = γ := by
    rcases Finset.mem_union.mp hgG with h | h
    · exact absurd (hgf h) hgF
    · exact Finset.mem_singleton.mp h
  subst hgγ
  rcases BC.LftLe.freshBelow_to_fresh hfresh.1 hle rfl with h | h
  · exact Option.some.inj h
  · cases h with
    | mem hn => exact absurd hx hn

/-- **The invariant inside an `Eval-CallPtr-Body-*` step** (proof-side, B18): the simulation
    invariant `Env.SimInvariant` with `ghosts_frozen(Γ)` replaced by `returned_ghost_min(Γ)`
    (`doc/Proofs/llbca.typ`, § Environments, *Returned ghosts*). -/
structure Env.GhostSimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  /-- The structural part of the invariant. -/
  core : Env.CoreSimInvariant D Δ Γ held Ω
  /-- WF-CYCLE. -/
  closedCycles : Env.ClosedCycles (Env.consAnonList held Ω)
  /-- Counted borrow-dependency acyclicity. -/
  borrowDepAcyclic : (Env.consAnonList held Ω).BorrowDepAcyclic
  /-- `returned_ghost_min(Γ)`. -/
  returnedGhostMin : Γ.ReturnedGhostMin

theorem Env.SimInvariant.toGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) :
    Env.GhostSimInvariant D Δ Γ held Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.returnedGhostMin⟩

theorem Env.GhostSimInvariant.toSim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.GhostSimInvariant D Δ Γ held Ω)
    (hgf : Γ.GhostsFrozen) : Env.SimInvariant D Δ Γ held Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, hgf⟩

/-- Promoting the fresh lifetime `γ` of `Γ.freshBelow γ` to a ghost grows the ghosts: `γ` is a
    lifetime of `Γ.freshBelow γ`, and no frozen lifetime is below it (only `γ` is). -/
theorem LftCtx.freshBelow_ghostGrow {Γ : LftCtx} {γ : Lifetime} (hfresh : Γ.fresh γ) :
    (Γ.freshBelow γ).GhostGrow (Γ.freshBelowGhost γ) where
  bc := rfl
  anchors := rfl
  sub := Finset.subset_union_left
  newLft := by
    intro g hg hgΓ
    have hgγ : g = γ := by
      rcases Finset.mem_union.mp hg with h | h
      · exact absurd h hgΓ
      · exact Finset.mem_singleton.mp h
    subst hgγ
    exact (BC.LftCtx.mem_lifetimes_iff_live _).mpr (Finset.mem_insert_self _ _)
  newFrozen := by
    intro g hg hgΓ r hr hle
    have hgγ : g = γ := by
      rcases Finset.mem_union.mp hg with h | h
      · exact absurd h hgΓ
      · exact Finset.mem_singleton.mp h
    subst hgγ
    rcases BC.LftLe.freshBelow_to_fresh hfresh.1 hle rfl with h | h
    · exact hfresh.2.1 (Option.some.inj h ▸ hr)
    · exact BC.LftDead.not_live h ((Γ.freshBelow g).toLftCtx.frozenLive hr)

/-- **Promoting the fresh lifetime to a ghost** (B18, WP1): the invariant at
    `Γ.freshBelow γ` (where `γ` is live but not a ghost, as established by
    `reorganization_freshBelow_sim`) gives the in-step invariant at `Γ.freshBelowGhost γ`, which
    has the same underlying BC context and one more ghost, `γ`. -/
theorem Env.SimInvariant.promoteGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} {held : List Value} {Ω : Env} (hfresh : Γ.fresh γ)
    (hgf : Γ.GhostsFrozen) (h : Env.SimInvariant D Δ (Γ.freshBelow γ) held Ω) :
    Env.GhostSimInvariant D Δ (Γ.freshBelowGhost γ) held Ω := by
  exact ⟨h.core.grow (LftCtx.freshBelow_ghostGrow hfresh), h.closedCycles, h.borrowDepAcyclic,
    LftCtx.freshBelowGhost_returnedGhostMin hfresh hgf⟩


/-! ### `freeze_ptr` (RC-11b): the body context of a pointer call -/

/-- BC `freeze` is idempotent. -/
theorem BC.LftCtx.freeze_freeze (Γ : BC.LftCtx) : Γ.freeze.freeze = Γ.freeze := by
  ext x
  · rfl
  · simp only [BC.LftCtx.freeze, Finset.mem_union]
    tauto
  · rfl

/-- `freeze(freeze_ptr(Γ)) = freeze_ptr(Γ)`: the body context of a pointer call, used as the
    caller context of the callee simulation (`liftContext`), freezes to itself. -/
theorem LftCtx.freezePtr_freeze (Γ : LftCtx) : Γ.freezePtr.freeze = Γ.freezePtr := by
  refine LftCtx.ext' (BC.LftCtx.freeze_freeze Γ.toLftCtx) rfl ?_
  exact Finset.filter_true_of_mem fun p hp => Γ.freezePtr.anchorsFrozen p hp

/-- `Γ ≤ freeze(Γ)` and back, as BC contexts. -/
theorem BC.Ctx.Le.freeze_self (Γ : BC.LftCtx) : BC.Ctx.Le Γ Γ.freeze :=
  ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩

theorem BC.Ctx.Le.freeze_back (Γ : BC.LftCtx) : BC.Ctx.Le Γ.freeze Γ :=
  ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩

/-- A BC access in `Γ` is an access in `freeze(Γ)` (same live set and constraints). -/
theorem BC.Access.freeze {Γ : BC.LftCtx} :
    ∀ {τ : BC.Value} {ps : List BC.Proj} {k : BC.Capa} {τ' : BC.Value} {ps' : BC.PathElems},
      BC.Access Γ τ ps k τ' ps' → BC.Access Γ.freeze τ ps k τ' ps' := by
  intro τ ps k τ' ps' h
  have hle := BC.Ctx.Le.freeze_self Γ
  induction h with
  | base h₁ h₂ h₃ => exact .base h₁ h₂ h₃
  | derefBox hv h₁ h₂ _ ih => exact .derefBox hv h₁ h₂ ih
  | derefMutBorrow hv h₁ h₂ hk _ ih =>
      refine .derefMutBorrow hv h₁ h₂ ?_ ih
      rcases hk with h | h | h | ⟨β, h, hβ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨β, h, hle.lftLe hβ⟩))
  | derefSharedBorrow hv h₁ h₂ hk _ ih =>
      refine .derefSharedBorrow hv h₁ h₂ ?_ ih
      rcases hk with h | ⟨β, h, hβ⟩
      · exact Or.inl h
      · exact Or.inr ⟨β, h, hle.lftLe hβ⟩
  | enterMutableLoan hv hdead h₁ h₂ _ ih =>
      refine .enterMutableLoan hv ?_ h₁ h₂ ih
      cases hdead with
      | mem hn => exact .mem hn
      | empty => exact .empty
  | enterSharedLoan hv hne h₁ h₂ _ ih => exact .enterSharedLoan hv hne h₁ h₂ ih
  | enterReservedLoan hv hlive hk h₁ h₂ _ ih =>
      refine .enterReservedLoan hv hlive ?_ h₁ h₂ ih
      rcases hk with h | h | h | ⟨β, h, hβ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨β, h, hle.lftLe hβ⟩))
  | fieldTuple hv hget h₁ h₂ _ ih => exact .fieldTuple hv hget h₁ h₂ ih
  | fieldCons hv hget h₁ h₂ _ ih => exact .fieldCons hv hget h₁ h₂ ih

theorem BC.EnvAccess.freeze {Γ : BC.LftCtx} {Ω : BC.Env} {p : BC.Place} {k : BC.Capa}
    {τ' : BC.Value} {π : BC.Path} (h : BC.EnvAccess Γ Ω p k τ' π) :
    BC.EnvAccess Γ.freeze Ω p k τ' π := by
  obtain ⟨hf, hl, ha, hπ⟩ := h
  exact .base hf hl (BC.Access.freeze ha) hπ

/-- A place in `freeze(Γ)` is a place in `Γ`. -/
theorem Place.of_freeze {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {k : Capa} {v : Value}
    {π : Path} (h : Place Γ.freeze Ω p k v π) : Place Γ Ω p k v π := by
  cases h with
  | base hf hl he => exact .base hf hl (he.mono (BC.Ctx.Le.freeze_back Γ))

/-- The simulation invariant in `freeze(Γ)` holds in `freeze_ptr(Γ)`, which only has more
    anchors (RC-11b). -/
theorem Env.SimInvariant.toFreezePtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ.freeze [] Ω) : Env.SimInvariant D Δ Γ.freezePtr [] Ω := by
  have hle : BC.Ctx.Le Γ.freeze.toLftCtx Γ.freezePtr.toLftCtx :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  refine h.mono hle (hle.killSet _)
    (TransSub.of_constraints subset_rfl (fun _ hc => .assum hc) (fun _ hr _ => hr)
      (fun _ hr => Γ.freeze.toLftCtx.frozenLive hr))
    subset_rfl subset_rfl (fun _ hd => hd) (fun _ ha => ha)
    (fun ht => h.core.wellFormedAndLive.tyVarsWf.frozen ht)
    (fun hc => h.core.wellFormedAndLive.tyVarsWf.forget hc)
    (fun _ hg => Finset.mem_union_left _ (Γ.ghostsLive hg))
    (fun _ _ _ ha => Finset.mem_union_left _ (Finset.mem_filter.mp ha).1)

end BorrowCheck.LLBCA

end
