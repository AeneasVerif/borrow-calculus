module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkChain
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.HeaderRaise

/-!
# P3D along the post-phase walk (round 41)

R-WALKP3D (`reports/bc3-inv-walkcarry.md` §1.1): a walk step keeps P3D. Round 59 (K11″ D8,
K-WALK): the walk carries `Env.P3DNext` (`Env.PostWalkStep.p3DNext`); round m1: a current-frame
step by `Env.P3DNext.of_outFrames_eq`, the leaves by `Env.TrackedCrossPromiseNext.leaf_m1w3` and
`Env.OuterLoansLandedDNext.leaf_m1w3` (up to the residues `leafInSite*`), an outer chain by
`Env.P3DNext.chain_m3w3` (round m3) off its written node, the residues `raise*` at or below it.
The former TU-D-threaded `PostWalkStep.p3D` is deleted with TU-D, its
leaf lemmas below kept (TU-D form, rounds 41–48):
* a ⊥ leaf (`Env.PostWalkStepB`): `Env.P3D.envWrite_bot` at the inserted node;
* a VML leaf (`Env.PostWalkStepV`) at a frozen `ρ` tracked out (`Γ.frozen ⊆ Φ k`): the VML is a
  dead end for the spines and the crossing walk (`Value.virtualMutLoan_deadEnd_ws`), and the only
  new loan, its own, has its initial lifetime `ρ ∈ Φ k` (`Env.P3D.envWrite_vml`);
* round 42: a VML leaf whose `ρ` is hidden by an enclosing fold of the same binding (`ρ ∈ ηs`):
  the new loan is landed by the hiding-chain disjunct of `Value.LandedAt`, read at the fold kept
  above the write (`Env.P3D.envWrite_vml`'s second case);
* round 44: the hidden `ρ` of a VML leaf is always directly enclosed (`Env.WalkLeafOk`, route R1
  of `reports/bc3-inv-p3drest.md`), so the VML kind is closed; a chain was the residue
  `walkP3DRest` (split round m3);
* round 44: `Value.RaiseWrap.hdrChain` decomposes a raise into its leaf's write and header writes
  (`Cleanup/HeaderRaise.lean`), so a chain step's P3D reduces to the leaf (above) and the
  vacuity of each raise's escapes at its fold's fields (`Env.HdrEscFree`, F-WKC3′'s obligation).
  Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The parked walk order (round m136D)

Round m136D (`reports/bc3-wD-m135.md` Checkpoints 2–3, plan P1): the walk order
(`Env.WalkNoSiteAbove`, round m5) and the realization dispatch (`Env.WalkRealizeOk`, round m8) are
no longer conjuncts of `Env.PostWalkStep`; they were read only by the `Env.P3DNext` transports of
this file (parked since round m132D), which now take the ordered step
`Env.PostWalkStepOrd_m136D` as an explicit hypothesis. Their producers (the leaf / same-children
lemmas `Env.WalkNoSiteAbove.of_leaf_m9w3`, `Env.WalkRealizeOk.of_vml_m9w3`, …) are deleted with the
dispatch that used them. Nothing reached from the top-level theorem reads this section. -/

/-- Proof-only (round m5, Route A′ of `reports/bc3-inv-siteinside-m4.md`): **the walk realizes
    an outer RightForget or activation site before writing inside its node**: no pending site of
    those classes (`Value.PendingSiteRA`, at the step's context `Env.hctx Γ Ω`) lies strictly above
    a position written by the step. Stated on the environments: for every binding `i` the step
    updates and every write `x` at `W` of its root giving the new root that changes the node there
    (`x ≠ u`; `W` is then at or above the step's write position). -/
def Env.WalkNoSiteAbove (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (i : Nat) (b : BC.Binder) (root out x u : Value) (W : PathElems),
    Ω.bindings[i]? = some (b, root) → Ω' = Ω.update i out → Write root W x out →
    Read root W u → x ≠ u → ∀ Q Z, W = Q ++ Z → Z ≠ [] →
    ¬ Value.PendingSiteRA D Δ (Env.hctx Γ Ω) root Q

/-- Proof-only (round m8, w3, approved): **the walk de-reserves a pending site's node only when
    its subjects are landed**: when a step rewrites the node at `W` keeping its children (the
    de-reservation `RL(true) ↦ RL(false)`; every other leaf, and every ancestor of a leaf,
    changes a child) and `W` is a pending site's node (`Value.PendingSite`, at
    `Env.hctx Γ Ω`), every subject at `W` of a lifetime not frozen is landed before the step, and
    so is (promise-landed) a subject at `X` of an exposed borrow's content at `S`,
    `W = S ++ deref :: X`. The dispatch it encodes (`reports/bc3-w3-m7.md` §1.4): an activation
    site whose node is an unlanded subject is realized by an ARL wrap (its content becomes
    activated content), not by a de-reservation. -/
def Env.WalkRealizeOk (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (i : Nat) (b : BC.Binder) (root out x u : Value) (W : PathElems),
    Ω.bindings[i]? = some (b, root) → Ω' = Ω.update i out → Write root W x out →
    Read root W u → x ≠ u → (∀ e, x.childAt e = u.childAt e) →
    Value.PendingSite D Δ (Env.hctx Γ Ω) root W →
    (∀ a, root.LandSubjectAt W a → a ∉ Γ.frozen → root.LandedAt D Ω W a) ∧
    ∀ (S X : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value) (a : Lifetime), W = S ++ .deref :: X →
      Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.ExposedMB D S → w.LandSubjectAt X a →
      a ∉ Γ.frozen → Value.PromiseLanded D Ω root S w τ_p X a


/-- Proof-only (round m136D; the definition of `Env.PostWalkStep` before round m136D): **a walk
    step under the walk order**. Read only by the parked `Env.PostWalkStep.p3DNext`. -/
def Env.PostWalkStepOrd_m136D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  (Env.PostWalkStepW D Δ Γ Tr Ω Ω' ∧ Env.WalkNoSiteAbove D Δ Γ Ω Ω' ∧
    Env.WalkRealizeOk D Δ Γ Ω Ω') ∨
    (Env.PostWalkStepDRG D Δ Γ Tr Ω Ω' ∧ Env.WalkNoSiteAbove D Δ Γ Ω Ω')

/-- **A pending site is kept by a write passing a fold inside its node** (round m3, w3): every
    site class (`Value.SiteRF.writeIn_fold_m3w3`, `Value.SiteAct.writeIn_fold_m3w3`,
    `Value.SiteDR.writeIn_fold_m3w3`, `Value.SiteDB.writeBelow_m3w3`). -/
theorem Value.BelowPendingSite.writeIn_siteFold_m3w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γh : BC.LftCtx} {root out x v : Value} {τ : BC.Ty} {Q₀ Q₁ R Z Q_K P' : PathElems}
    {k' : Nat} {T' : String} {n' : Nat} {hd' : Option AdtHeader} {τs' : List BC.Ty}
    {vs' : List Value} {ηs' : List Lifetime} {ζ' : Option Lifetime} {φ' : Bool}
    (hw : Write root (Q₀ ++ Q₁ ++ Z) x out) (hZ : Z ≠ [])
    (hanc : root.TypeAnchor D Q₀ v τ) (hsite : Value.SiteAt D Δ Γh v τ Q₁)
    (hWK : Q₀ ++ Q₁ ++ Z = Q_K ++ .field k' :: P')
    (hK : Read root Q_K (.adt T' n' false hd' τs' vs' ηs' ζ' φ')) (hQK : Q₀ ++ Q₁ <+: Q_K)
    (hxH : x.HoldsLiveRes → ∀ m, Read root (Q₀ ++ Q₁ ++ Z) m → m.HoldsLiveRes) :
    Value.BelowPendingSite D Δ Γh out (Q₀ ++ Q₁ ++ R) := by
  obtain ⟨Zf, rfl⟩ := hQK
  have hZ' : Z = Zf ++ .field k' :: P' := by simpa [List.append_assoc] using hWK
  subst hZ'
  refine Value.BelowPendingSite.writeIn_fold_m3w3 hw hanc hsite (fun v' hwv hKv hx => ?_) hK
    hxH
  rcases hsite.cases_m2w3 with hs | hs | hs | hs
  · exact .inl (hs.writeIn_fold_m3w3 hwv hKv hx)
  · exact .inr (.inl (hs.writeIn_fold_m3w3 hwv hKv hx))
  · exact .inr (.inr (.inl (hs.writeIn_fold_m3w3 hwv hKv hx)))
  · exact .inr (.inr (.inr (hs.writeBelow_m3w3 hwv hZ hx)))

/-- **Under the walk order, a RightForget or activation site is kept** (round m5, Route A′): a
    step writing strictly inside a pending site's node of those classes is excluded by
    `Env.WalkNoSiteAbove` unless the write changes nothing. -/
theorem Value.BelowPendingSite.of_noSiteAbove_m5w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder} {root out x u v : Value} {τ : BC.Ty}
    {Q₀ Q₁ R Z : PathElems} (hNS : Env.WalkNoSiteAbove D Δ Γ Ω (Ω.update i out))
    {Γh : BC.LftCtx} (hΓh : Γh = Env.hctx Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root (Q₀ ++ Q₁ ++ Z) x out) (hr : Read root (Q₀ ++ Q₁ ++ Z) u)
    (hZ : Z ≠ []) (hanc : root.TypeAnchor D Q₀ v τ)
    (hs : Value.SiteRF D Δ Γh v τ Q₁ ∨ Value.SiteAct D Δ Γh v τ Q₁) :
    Value.BelowPendingSite D Δ Γh out (Q₀ ++ Q₁ ++ R) := by
  by_cases hxu : x = u
  · subst hxu
    obtain rfl := Call.Write.same_of_read hr hw
    exact ⟨Q₀ ++ Q₁, R, rfl, Q₀, Q₁, v, τ, rfl, hanc,
      hs.elim (fun h => .inl h) fun h => .inr (.inl h)⟩
  · subst hΓh
    exact absurd ⟨Q₀, Q₁, v, τ, rfl, hanc, hs⟩
      (hNS i b root out x u _ hget rfl hw hr hxu (Q₀ ++ Q₁) Z rfl hZ)

/-- **R-SITEKEEP for a chain** (round m3, w3; round m5): the chain's raised node written strictly
    inside a pending site's node above `P` keeps a pending site: RightForget and activation sites
    by the walk order (`Value.BelowPendingSite.of_noSiteAbove_m5w3`), dead-borrow-type sites and
    sites at or above the chain's anchor through the anchor's fold
    (`Value.BelowPendingSite.writeIn_siteFold_m3w3`); otherwise the residue
    `Env.WalkParked_m132D.leafInSiteDeadRight`. -/
theorem Env.WalkOpen.chainInPendingSite_m3w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hwpark : Env.WalkParked_m132D D)
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {root out u x : Value} {W : PathElems}
    (h : Env.PostWalkStepCAt D Δ Γ Tr Ω i root out W u x)
    (hNS : Env.WalkNoSiteAbove D Δ Γ Ω (Ω.update i out))
    (hout : (Ω.update i out).outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx}
    (hΓh : Γh = Env.hctx Γ Ω) {P : PathElems}
    (hin : Value.WriteInPendingSite D Δ Γh root P W) :
    Value.BelowPendingSite D Δ Γh out P := by
  obtain ⟨⟨xn, hget⟩, hw, hr, hxH⟩ := h.facts_m3w3
  obtain ⟨Q, R, Z, rfl, rfl, hZ, Q₀, Q₁, v, τ, rfl, hanc, hsite⟩ := id hin
  obtain ⟨xn', Q_K, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R', P₁, f', c, lf, hW, -, -, -, -, hrK,
    -⟩ := id h
  have hxH' : x.HoldsLiveRes → ∀ m, Read root (Q₀ ++ Q₁ ++ Z) m → m.HoldsLiveRes :=
    fun hx => absurd hx hxH
  rcases hsite.cases_m2w3 with hs | hs | hs | hs
  · exact Value.BelowPendingSite.of_noSiteAbove_m5w3 hNS hΓh hget hw hr hZ hanc (.inl hs)
  · exact Value.BelowPendingSite.of_noSiteAbove_m5w3 hNS hΓh hget hw hr hZ hanc (.inr hs)
  · by_cases hQK : Q₀ ++ Q₁ <+: Q_K
    · exact Value.BelowPendingSite.writeIn_siteFold_m3w3 hw hZ hanc hsite hW hrK hQK hxH'
    · exact hwpark.leafInSiteDeadRight (.inl (.inr ⟨u, h⟩)) hout hget hw hZ hanc hs hW hrK hQK
  · exact Value.BelowPendingSite.writeIn_m3w3 hw hZ hanc hsite
      (fun v' hwv hx => .inr (.inr (.inr (hs.writeBelow_m3w3 hwv hZ hx)))) hxH'

/-- **R-SITEKEEP** (round m1, w3; what `Env.OuterLoansLandedDNext.leaf_m1w3` and
    `Env.TrackedCrossPromiseNext.leaf_m1w3` leave open): a leaf (⊥, VML, de-reservation, ARL)
    written in an outer frame strictly inside the node of a pending realization site above the
    position `P` (`Value.WriteInPendingSite`) keeps a pending site above `P`. Round m5: RightForget
    and activation sites by the walk order (`Value.BelowPendingSite.of_noSiteAbove_m5w3`),
    dead-borrow-type sites and Dead-Right sites at or above the walk's anchor `Q_K` (`hK`: the
    leaf is written in a field of the fold at `Q_K`) by round m3's transports; the rest is the
    residue `Env.WalkParked_m132D.leafInSiteDeadRight`. -/
theorem Env.WalkOpen.leafInPendingSite_m2w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hwpark : Env.WalkParked_m132D D)
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {b : BC.Binder} {root out x u : Value}
    (h : (Env.PostWalkStepB D Δ Γ Tr Ω (Ω.update i out) ∨
      Env.PostWalkStepV D Δ Γ Tr Ω (Ω.update i out) ∨
      Env.PostWalkStepR D Δ Γ Tr Ω (Ω.update i out) ∨
      Env.PostWalkStepA D Δ Γ Tr Ω (Ω.update i out)) ∨
      Env.PostWalkStepDR D Δ Γ Ω (Ω.update i out))
    (hNS : Env.WalkNoSiteAbove D Δ Γ Ω (Ω.update i out))
    (hout : (Ω.update i out).outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx}
    (hΓh : Γh = Env.hctx Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) {W P : PathElems}
    (hw : Write root W x out) (hr : Read root W u) (hxH : ¬ x.HoldsLiveRes)
    (hK : ∃ (Q_K P' : PathElems) (k' : Nat) (T' : String) (n' : Nat) (hd' : Option AdtHeader)
      (τs' : List BC.Ty) (vs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime)
      (φ' : Bool), W = Q_K ++ .field k' :: P' ∧
        Read root Q_K (.adt T' n' false hd' τs' vs' ηs' ζ' φ'))
    (hin : Value.WriteInPendingSite D Δ Γh root P W) :
    Value.BelowPendingSite D Δ Γh out P := by
  obtain ⟨Q, R, Z, rfl, rfl, hZ, Q₀, Q₁, v, τ, rfl, hanc, hsite⟩ := hin
  obtain ⟨Q_K, P', k', T', n', hd', τs', vs', ηs', ζ', φ', hWK, hKr⟩ := hK
  have hxH' : x.HoldsLiveRes → ∀ m, Read root (Q₀ ++ Q₁ ++ Z) m → m.HoldsLiveRes :=
    fun hx => absurd hx hxH
  rcases hsite.cases_m2w3 with hs | hs | hs | hs
  · exact Value.BelowPendingSite.of_noSiteAbove_m5w3 hNS hΓh hget hw hr hZ hanc (.inl hs)
  · exact Value.BelowPendingSite.of_noSiteAbove_m5w3 hNS hΓh hget hw hr hZ hanc (.inr hs)
  · by_cases hQK : Q₀ ++ Q₁ <+: Q_K
    · exact Value.BelowPendingSite.writeIn_siteFold_m3w3 hw hZ hanc hsite hWK hKr hQK hxH'
    · exact hwpark.leafInSiteDeadRight (h.imp_left .inl) hout hget hw hZ hanc hs hWK hKr hQK
  · exact Value.BelowPendingSite.writeIn_m3w3 hw hZ hanc hsite
      (fun v' hwv hx => .inr (.inr (.inr (hs.writeBelow_m3w3 hwv hZ hx)))) hxH'

/-- **A write at a pending site's own node keeping its children keeps its subject landed or
    pending** (round m8, w3): `Env.WalkRealizeOk`, or the write changes nothing. Replaces the
    residue `realizeAtSiteLanded`. -/
theorem Env.WalkRealizeOk.landed_m8w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out x u : Value} {P : PathElems}
    (hRO : Env.WalkRealizeOk D Δ Γ Ω (Ω.update i out)) {Γh : BC.LftCtx}
    (hΓh : Γh = Env.hctx Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root P x out) (hr : Read root P u) (hsame : ∀ e, x.childAt e = u.childAt e)
    (hsite : Value.PendingSite D Δ Γh root P) {a : Lifetime} (hl₀ : root.LandSubjectAt P a)
    (hlift : root.LandedAt D Ω P a → out.LandedAt D Ω P a) (ha : a ∉ Γ.frozen) :
    out.LandedAt D Ω P a ∨ Value.BelowPendingSite D Δ Γh out P := by
  by_cases hxu : x = u
  · subst hxu
    obtain rfl := Call.Write.same_of_read hr hw
    exact .inr ⟨P, [], by simp, hsite⟩
  · subst hΓh
    exact .inl (hlift ((hRO i b root out x u P hget rfl hw hr hxu hsame hsite).1 a hl₀ ha))

/-- **A write at a pending site's own node keeping its children keeps a promise subject there
    promise-landed or pending** (round m8, w3): as `Env.WalkRealizeOk.landed_m8w3`. Replaces the
    residue `realizeAtSitePromise`. -/
theorem Env.WalkRealizeOk.promise_m8w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out x u : Value} {S X : PathElems}
    (hRO : Env.WalkRealizeOk D Δ Γ Ω (Ω.update i out)) {Γh : BC.LftCtx}
    (hΓh : Γh = Env.hctx Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root (S ++ .deref :: X) x out) (hr : Read root (S ++ .deref :: X) u)
    (hsame : ∀ e, x.childAt e = u.childAt e)
    (hsite : Value.PendingSite D Δ Γh root (S ++ .deref :: X)) {ℓ : LoanId} {α₀ a : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hmr : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (he₀ : root.ExposedMB D S)
    (hl₀ : w.LandSubjectAt X a)
    (hlift : Value.PromiseLanded D Ω root S w τ_p X a →
      Value.PromiseLanded D Ω out S w' τ_p X a) (ha : a ∉ Γ.frozen) :
    Value.PromiseLanded D Ω out S w' τ_p X a ∨
      Value.BelowPendingSite D Δ Γh out (S ++ .deref :: X) := by
  by_cases hxu : x = u
  · subst hxu
    obtain rfl := Call.Write.same_of_read hr hw
    exact .inr ⟨_, [], by simp, hsite⟩
  · subst hΓh
    exact .inl (hlift ((hRO i b root out x u _ hget rfl hw hr hxu hsame hsite).2 S X ℓ α₀ α
      τ_p_0 τ_p w a rfl hmr he₀ hl₀ ha))

/-- No folded spine passes a virtual mutable loan. -/
theorem Value.virtualMutLoan_not_spine_ws {α₀ α : Lifetime} {v : Value} {τ_f : BC.Ty}
    {τs : List BC.Ty} {e : PathElem} {Y : PathElems} :
    ¬ (Value.virtualMutLoan α₀ α v τ_f τs).FoldedSpineAlong (e :: Y) := by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]

/-- No crossing walk passes a virtual mutable loan (F4: the value-level loan step asks a node
    folded spines pass). -/
theorem Value.virtualMutLoan_not_cross_ws {α₀ α : Lifetime} {v : Value} {τ_f : BC.Ty}
    {τs : List BC.Ty} {τ u : BC.Ty} {e : PathElem} {Y : PathElems} :
    ¬ Value.StructAtD D false (.virtualMutLoan α₀ α v τ_f τs) τ (e :: Y) u := by
  intro h
  generalize hx : Value.virtualMutLoan α₀ α v τ_f τs = x at h
  generalize hP : e :: Y = P at h
  induction h with
  | nil => cases hP
  | tyIte hlt => exact Bool.false_ne_true hlt
  | tyMutLoan hlt => exact Bool.false_ne_true hlt
  | tyShrLoan hlt => exact Bool.false_ne_true hlt
  | botBelow hlt => exact Bool.false_ne_true hlt
  | tyResLoan hlt => exact Bool.false_ne_true hlt
  | resLoanCur hlt => exact Bool.false_ne_true hlt
  | resBorrow hlt => exact Bool.false_ne_true hlt
  | tyMutLoanE _ ih => exact ih hx hP
  | tyShrLoanE _ ih => exact ih hx hP
  | vLoan _ hs =>
      subst hx
      exact Value.virtualMutLoan_not_spine_ws (hs rfl)
  | ite => cases hx
  | vIte => cases hx
  | box => cases hx
  | mutBorrow => cases hx
  | tuple => cases hx
  | cons => cases hx
  | adt => cases hx

/-- **P3D across the insertion of a VML whose initial lifetime is tracked out at every depth, or
    hidden by a fold enclosing it** (`hρ`; round 42: the second disjunct, the direct case of the
    hiding-chain disjunct of `Value.LandedAt`): the VML is a dead end for the spines and the
    crossing walk, and the only loan it adds is its own. Round m132D: the soft arm `hLLs` is an explicit hypothesis (before, the
    optional soft arm of `Env.P3D.update_tuD`, defaulting to the deleted row
    `Env.P3DTransportOpen.softTransport`); no caller. -/
theorem Env.P3D.envWrite_vml {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {ρ : Lifetime} {N : Value} {τ_N : BC.Ty} (h : Env.P3D D L Φ Ω) (hr : EnvRead Ω π N)
    (hw : EnvWrite Ω π (.virtualMutLoan ρ ρ N τ_N []) Ω')
    (hρ : (∀ k, ρ ∈ Φ k) ∨ ∃ (Q : PathElems) (e : PathElem) (S : PathElems) (Tau : String)
      (n : Nat) (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      π.projs = Q ++ e :: S ∧ EnvRead Ω ⟨π.pos, Q⟩ (.adt Tau n false αs τs υs ηs ζ φ) ∧
        ρ ∈ ηs)
    (hLLs : ∀ (i : Nat) (b : Binder) (root out : Value), Ω.bindings[i]? = some (b, root) →
      Ω' = Ω.update i out → ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime),
      out.SoftLoanAt P α₀ → α₀ ∉ Φ k →
      out.LandedAt D Ω P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
        root.LandSubjectAt P₀ α₀' ∧ α₀' ∉ Φ k ∧
          (root.LandedAt D Ω P₀ α₀' → out.LandedAt D Ω P α₀)) :
    Env.P3D D L Φ Ω' := by
  have hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') :=
    Env.ChainSubTuD.iterate_of_envWrite hr hw rfl rfl
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      obtain ⟨u, hru⟩ := Write.read_source_tuD hwr
      refine h.update_tuD hget (fun k S ℓ α₀ α τ_p_0 τ_p w hm htr hcr => ?_)
        (fun k P α₀ hlo hn => ?_) hC (hLLs _ _ _ _ hget rfl)
      · obtain ⟨hcr₀, w₀, hm₀⟩ := Value.CrossableD.write_back_deadEnd_tuD hwr hru
          (fun _ _ => Value.virtualMutLoan_not_spine_ws)
          (fun _ _ _ _ => Value.virtualMutLoan_not_cross_ws) hcr hm
        exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hm₀, htr, hcr₀⟩
      · by_cases hWP : π.projs <+: P
        · left
          obtain ⟨T, rfl⟩ := hWP
          cases T with
          | nil =>
              obtain ⟨n, hrn, hn'⟩ := hlo.split_tuD
              rw [List.append_nil] at hrn
              obtain rfl := Read.det hrn hwr.readback
              rcases hn' with (⟨_, _, _, _, _, hx⟩ | ⟨_, _, _, _, hx⟩) |
                ⟨_, _, _, _, _, _, _, _, _, _, hx, -⟩
              · cases Read.det hx (.base rfl rfl)
              · cases Read.det hx (.base rfl rfl)
                rcases hρ with hρ | ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩
                · exact absurd (hρ k) hn
                · cases hrf with
                  | base hl' hrQ =>
                      rw [hl] at hl'
                      cases hl'
                      have hwr' := hwr
                      rw [hQ] at hwr'
                      obtain ⟨υs', hrQ'⟩ := Write.adt_prefix hwr' hrQ
                      exact .inr (.inr (.inr ⟨Q, e, S, Tau, n, αs, τs, υs', ηs, ζ, φ,
                        by simp [hQ], hrQ', .inl hη⟩))
              · cases Read.det hx (.base rfl rfl)
          | cons e Y =>
              exact .inl fun hs => Value.virtualMutLoan_not_spine_ws
                ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2
        · exact .inr ⟨P, α₀, hlo.write_tuD (Write.reverse_tuD hwr hru) hWP, hn,
            fun hl₀ => hl₀.write_tuD hwr hru hWP⟩

/-- **Crossability back across the write of a dead end with a loan child**
    (`reports/bc3-inv-p3dres.md`, the variant of `Value.CrossableD.write_back_deadEnd_tuD` for
    a written node `x` with a `.loan` child: the bad branch of `Value.CrossableD.write_back_tuD`
    would need a walk through `x`). -/
theorem Value.CrossableD.write_back_loanChild {root root' x u c : Value} {W S : PathElems}
    (hw : Write root W x root') (hr : Read root W u) (hxc : x.childAt .loan = some c)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ τ e Y A, ¬ Value.StructAtD D false x τ (e :: Y) A) (hc : root'.CrossableD D S)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    root.CrossableD D S ∧ ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
  rcases Value.CrossableD.write_back_tuD hw hr hc hm
      fun h => absurd h (Value.not_holdsLiveRes_of_noSpine_tuD hxS) with
    h | ⟨Q, v, τ, R, P₂, A, -, hanc, hst, hbad⟩
  · exact h
  · exfalso
    have hrx := hw.readback
    rcases hbad with hWQ | ⟨Z, e, Y, rfl, hZ⟩
    · obtain rfl := hanc.eq_of_deadEnd_tuD hrx hxS hWQ
      obtain ⟨-, -, hrQ, -⟩ := hanc
      obtain rfl := Read.det hrQ hrx
      cases R with
      | nil => exact hxW _ _ _ _ hst
      | cons r R => exact hxW _ _ _ _ hst
    · obtain ⟨-, -, hrQ, -⟩ := hanc
      obtain ⟨n, hrn, hrest⟩ := Read.split hrx
      obtain rfl := Read.det hrn hrQ
      obtain ⟨τ', hst'⟩ := hst.split_tuD hZ hrest
      exact hxW _ _ _ _ hst'

/-- **P3D across the write of a reserved loan without a current** `RL(false)` at a binding
    (`reports/bc3-inv-p3dres.md`): a dead end for the folded spines and the crossing walk, with no
    loan of its own at its position. Round m132D: the soft arm `hLLs` is an explicit hypothesis (before, the
    optional soft arm of `Env.P3D.update_tuD`, defaulting to the deleted row
    `Env.P3DTransportOpen.softTransport`); no caller. The written `RL(false)` is itself a new soft
    subject (F-QF1 (c), K-END), owed by `hLLs`. -/
theorem Env.P3D.envWrite_resFalse {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {b : Binder} {root out : Value} {W : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p : BC.Ty} {v_c : Value} {vis : Bool} {τ_f : BC.Ty}
    {τs_l : List BC.Ty} (h : Env.P3D D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W (.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) out)
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] (Ω.update i out)))
    (hLLs : ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), out.SoftLoanAt P α₀ → α₀ ∉ Φ k →
      out.LandedAt D Ω P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
        root.LandSubjectAt P₀ α₀' ∧ α₀' ∉ Φ k ∧
          (root.LandedAt D Ω P₀ α₀' → out.LandedAt D Ω P α₀)) :
    Env.P3D D L Φ (Ω.update i out) := by
  have hxS : ∀ e Y, ¬ (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).FoldedSpineAlong
      (e :: Y) := fun e Y hs => by simp [Value.FoldedSpineAlong] at hs
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  refine h.update_tuD hget (fun k S ℓ' a₀ a τ_p_0 τ_p' w hm htr hcr => ?_)
    (fun k P a₀ hl hn => ?_) hC hLLs
  · obtain ⟨hcr₀, w₀, hm₀⟩ := Value.CrossableD.write_back_loanChild hw hr (c := v_c) rfl hxS
      (fun _ _ _ _ => Value.StructAtD.not_of_noSpine_tuD hxS) hcr hm
    exact ⟨S, ℓ', a₀, a, τ_p_0, τ_p', w₀, hm₀, htr, hcr₀⟩
  · rcases Value.HardLoanAt.write_back_deadEnd_tuD hw hr hxS
      Value.inert_resLoan_tuD.2.2.2.2.2.2.2.1 hl with hL | ⟨hl₀, hlift⟩
    · exact .inl hL
    · exact .inr ⟨P, a₀, hl₀, hn, hlift⟩

/-- **A hard loan across an ARL insertion** (`reports/bc3-inv-p3darl.md` §1, the landing half,
    for any wrapped node): at or below the ARL it is the ARL's content (`InArlArbContent`), the
    ARL itself is no hard loan, and elsewhere the loan and its landing are read back across the
    write. -/
theorem Value.HardLoanAt.arlIns {E : Env} {root out N : Value} {W P : PathElems}
    {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty} {α₀ : Lifetime} (hr : Read root W N)
    (hw : Write root W (.activatedResLoan α' τ_p' τ_c' β' X N) out)
    (hl : out.HardLoanAt P α₀) :
    out.LandedAt D E P α₀ ∨
      (root.HardLoanAt P α₀ ∧ (root.LandedAt D E P α₀ → out.LandedAt D E P α₀)) := by
  by_cases hWP : W <+: P
  · left
    obtain ⟨T, rfl⟩ := hWP
    obtain ⟨m, hrm, hm⟩ := hl.split_tuD
    obtain ⟨a, hra, hrest⟩ := Read.split (by simpa using hrm)
    obtain rfl := Read.det hra hw.readback
    cases T with
    | nil =>
        obtain rfl := Read.det hrest (.base rfl rfl)
        have hnl : ¬ (Value.activatedResLoan α' τ_p' τ_c' β' X N).IsLiveRes := fun h => h
        exact absurd hm (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))
          hnl α₀)
    | cons e R =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrest
        cases e with
        | loan => exact .inr (.inr (.inl ⟨W, R, _, rfl, hw.readback, .inr ⟨_, _, _, _, _, _, rfl⟩⟩))
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · exact .inr ⟨hl.write_tuD (Write.reverse_tuD hw hr) hWP, fun h => h.write_tuD hw hr hWP⟩

/-- **The landing half of P3D across an ARL insertion at a binding** (`walkP3DArl`'s landing
    half, round 48): `Env.P3D.update_tuD` at an empty tracked family, whose crossing premise is
    vacuous. Round m132D: the soft arm `hLLs` is an explicit hypothesis (before, the
    optional soft arm of `Env.P3D.update_tuD`, defaulting to the deleted row
    `Env.P3DTransportOpen.softTransport`); no caller. -/
theorem Env.OuterLoansLandedD.update_arlIns {Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {b : Binder} {root out N : Value} {W : PathElems} {α' β' : Option Lifetime}
    {τ_p' τ_c' X : BC.Ty} (h : Env.OuterLoansLandedD D Φ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root W N)
    (hw : Write root W (.activatedResLoan α' τ_p' τ_c' β' X N) out)
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] (Ω.update i out)))
    (hLLs : ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), out.SoftLoanAt P α₀ → α₀ ∉ Φ k →
      out.LandedAt D Ω P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
        root.LandSubjectAt P₀ α₀' ∧ α₀' ∉ Φ k ∧
          (root.LandedAt D Ω P₀ α₀' → out.LandedAt D Ω P α₀)) :
    Env.OuterLoansLandedD D Φ (Ω.update i out) := by
  have h0 : Env.P3D D (fun _ => ∅) Φ Ω :=
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ htr => by simp at htr, h⟩
  exact (h0.update_tuD hget (fun _ _ _ _ _ _ _ _ _ htr _ => by simp [Env.TrackedAtD] at htr)
    (fun k P α₀ hl hn => by
      rcases Value.HardLoanAt.arlIns (E := Ω) hr hw hl with hL | ⟨hl₀, hlift⟩
      · exact .inl hL
      · exact .inr ⟨P, α₀, hl₀, hn, hlift⟩) hC hLLs).2

/-! ### The landing half of `Env.P3DNext` across a leaf (round m1) -/

/-- **A subject at or below a written node with no folded spine below it is landed**, given the
    node's own subject is (`hat`): strictly below, it is off every folded spine. -/
theorem Value.LandedAt.atOrBelow_noSpine_m1w3 {E : Env} {root' x : Value} {W P : PathElems}
    {α₀ : Lifetime} (hrx : Read root' W x) (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hat : root'.LandSubjectAt W α₀ → root'.LandedAt D E W α₀)
    (h : root'.LandSubjectAt P α₀) (hWP : W <+: P) : root'.LandedAt D E P α₀ := by
  obtain ⟨T, rfl⟩ := hWP
  cases T with
  | nil =>
      rw [List.append_nil] at h ⊢
      exact hat h
  | cons e Y => exact .inl fun hs => hxS e Y (((Value.FoldedSpineAlong.append_iff_tuD hrx).mp hs).2)

/-- **A node that is neither a hard loan nor a soft node is no subject at its position.** -/
theorem Value.not_landSubjectAt_m1w3 {root' x : Value} {W : PathElems} {α₀ : Lifetime}
    (hrx : Read root' W x) (hxL : ¬ x.HardLoanAt [] α₀) (hxs : ¬ x.SoftNode α₀) :
    ¬ root'.LandSubjectAt W α₀ := by
  intro h
  obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD h
  obtain rfl := Read.det hrn hrx
  rcases hn with hh | hs
  · exact hxL hh
  · obtain ⟨m, hm, hsm⟩ := Value.softLoanAt_iff.mp hs
    obtain rfl := Read.det hm (.base rfl rfl)
    exact hxs hsm

/-- A de-reservation keeps the children of the reserved loan. -/
theorem Value.resLoan_flip_childAt_m8w3 {ℓ : LoanId} {α₀ β₀ : Lifetime} {α α' β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {v_c : Value} {vis : Bool} {τs_l : List BC.Ty} (e : PathElem) :
    (Value.resLoan false ℓ α₀ α' τ_p v_c vis β₀ β τ_f τs_l).childAt e =
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).childAt e := by
  cases e with
  | loan => rfl
  | _ => rfl

/-- **The landing half of `Env.P3DNext` across a leaf of the walk** (round m1; the Next form of
    `Env.P3D.envWrite_bot`, `Env.P3D.envWrite_vml`, `Env.P3D.envWrite_resFalse` and
    `Env.OuterLoansLandedD.update_arlIns`): `Env.OuterLoansLandedDNext.update_m1w3` at the
    written binding. A subject at or below the leaf is landed: below a ⊥, a VML or an `RL(false)`
    off the folded spines, below an ARL in its activated content; at a VML, its `ρ` is tracked
    out (`hΦ`) or hidden by an enclosing fold; at an `RL(false)`, the soft subject is the
    source's `RL(true)` hard subject of the same lifetime, its landing kept by a write of the same
    head (`Value.LandedAt.write_at_m1w3`). Any other
    subject is the source's, its pending site kept unless the leaf is written strictly inside the
    site's node (`Env.WalkOpen.leafInPendingSite_m2w3`). -/
theorem Env.OuterLoansLandedDNext.leaf_m1w3 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hwpark : Env.WalkParked_m132D D)
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (h : Env.PostWalkStepB D Δ Γ Tr Ω Ω' ∨ Env.PostWalkStepV D Δ Γ Tr Ω Ω' ∨
      Env.PostWalkStepR D Δ Γ Tr Ω Ω' ∨ Env.PostWalkStepA D Δ Γ Tr Ω Ω')
    (hout : Ω'.outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    (hll : Env.OuterLoansLandedDNext D Δ Γh Φ Ω) (hΦ : ∀ k a, a ∈ Γ.frozen → a ∈ Φ k)
    (hC : Env.ChainSubTuD Ω Ω') (hNS : Env.WalkNoSiteAbove D Δ Γ Ω Ω')
    (hRO : Env.WalkRealizeOk D Δ Γ Ω Ω') (hΓh : Γh = Env.hctx Γ Ω) :
    Env.OuterLoansLandedDNext D Δ Γh Φ Ω' := by
  have hgen : ∀ {i : Nat} {b : Binder} {root out x u : Value} {W : PathElems},
      (Env.PostWalkStepB D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepV D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepR D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepA D Δ Γ Tr Ω (Ω.update i out)) →
      (Ω.update i out).outFrames ≠ Ω.outFrames → Env.ChainSubTuD Ω (Ω.update i out) →
      Env.WalkNoSiteAbove D Δ Γ Ω (Ω.update i out) →
      Env.WalkRealizeOk D Δ Γ Ω (Ω.update i out) →
      Ω.bindings[i]? = some (b, root) → Write root W x out → Read root W u → ¬ x.HoldsLiveRes →
      (∃ (Q_K P' : PathElems) (k' : Nat) (T' : String) (n' : Nat) (hd' : Option AdtHeader)
        (τs' : List BC.Ty) (vs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime)
        (φ' : Bool), W = Q_K ++ .field k' :: P' ∧
          Read root Q_K (.adt T' n' false hd' τs' vs' ηs' ζ' φ')) →
      (∀ k P α₀, out.LandSubjectAt P α₀ → α₀ ∉ Φ k → W <+: P → out.LandedAt D Ω P α₀ ∨
        (P = W ∧ root.LandSubjectAt P α₀ ∧ (root.LandedAt D Ω P α₀ → out.LandedAt D Ω P α₀) ∧
          ∀ e, x.childAt e = u.childAt e)) →
      Env.OuterLoansLandedDNext D Δ Γh Φ (Ω.update i out) := by
    intro i b root out x u W hs ho hC' hNS' hRO' hget hw hr hxH hK hbelow
    refine hll.update_m1w3 hget (fun k P α₀ hl hn => ?_) hC'
    rcases Value.LandSubjectAt.next_back_m1w3 (Γh := Γh) hw hr (fun hx => absurd hx hxH)
        (hbelow k P α₀ hl hn) hl with hL | ⟨hl₀, hlift, hpend⟩
    · exact .inl hL
    · refine .inr ⟨hl₀, hlift, fun hP => ?_⟩
      rcases hpend hP with hP' | hin | ⟨rfl, hsite, hsame⟩
      · exact .inr hP'
      · exact .inr (Env.WalkOpen.leafInPendingSite_m2w3 hwpark (.inl hs) hNS' ho hΓh hget hw hr hxH hK hin)
      · exact hRO'.landed_m8w3 hΓh hget hw hr hsame hsite hl₀ hlift fun hf => hn (hΦ k α₀ hf)
  rcases h with hB | hV | hR | hA
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, c, τ_b, f', -, hget,
      -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := id hB
    have hw : Write root (Q ++ .field k :: P) (.bot (some c) τ_b) out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl rfl hwP) hwK
    have hxS : ∀ e Y, ¬ (Value.bot (some c) τ_b).FoldedSpineAlong (e :: Y) := fun _ _ =>
      Value.not_foldedSpineAlong_of_childAt_tuD Value.bot_deadEnd_tuD
    exact hgen (.inl hB) hout hC hNS hRO hget hw
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl hrc))
      (fun hx => by simp [Value.HoldsLiveRes] at hx) ⟨Q, P, k, T, n, _, τs, vs, ηs, ζ, φ, rfl, hrK⟩
      fun _ _ α₀ hl _ hWP =>
        .inl (Value.LandedAt.atOrBelow_noSpine_m1w3 hw.readback hxS
          (fun hl' => absurd hl' (Value.not_landSubjectAt_m1w3 hw.readback
            (Value.not_hardLoanAt_tuD Value.bot_not_loanAt_tuD
              (Value.not_isLiveRes_of_noSpine_tuD hxS) α₀)
            fun hs => by simp [Value.SoftNode] at hs)) hl hWP)
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, N, ρ, τ_N, f', -,
      hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, hρ, -, rfl⟩ := id hV
    have hw : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl rfl hwP) hwK
    refine hgen (.inr (.inl hV)) hout hC hNS hRO hget hw
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl hrN))
      (fun hx => by simp [Value.HoldsLiveRes] at hx) ⟨Q, P, k, T, n, _, τs, vs, ηs, ζ, φ, rfl, hrK⟩
      fun k' _ α₀ hl hn hWP =>
        .inl (Value.LandedAt.atOrBelow_noSpine_m1w3 hw.readback
          (fun _ _ => Value.virtualMutLoan_not_spine_ws) (fun hl' => ?_) hl hWP)
    obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hl'
    obtain rfl := Read.det hrm hw.readback
    have hα : α₀ = ρ := by
      rcases hm with ((⟨vis, ℓ, a, τ_f, τs', hr'⟩ | ⟨a, v, τ_f, τs', hr'⟩) |
          ⟨ℓ, a₀, a, τ_p, v_c, vis, β₀, β, τ_f, τs', hr', -⟩) | hs
      · cases Read.det hr' (.base rfl rfl)
      · cases Read.det hr' (.base rfl rfl)
        rfl
      · cases Read.det hr' (.base rfl rfl)
      · obtain ⟨m', hm', hsm⟩ := Value.softLoanAt_iff.mp hs
        obtain rfl := Read.det hm' (.base rfl rfl)
        simp [Value.SoftNode] at hsm
    subst hα
    rcases hρ with hρf | ⟨-, π_f, e, S, Tau, n', αs', τs', υs, ηs', ζ', φ', hpos, hproj, hrf, hη⟩
    · exact absurd (hΦ k' α₀ hρf) hn
    · obtain ⟨p_f, Q_f⟩ := π_f
      change p_f = i at hpos
      change Q ++ .field k :: P = Q_f ++ e :: S at hproj
      subst hpos
      cases hrf with
      | base hl₁ hrQ =>
          have hl₂ : Ω.lookup p_f = some root := by simp [Env.lookup, hget]
          rw [hl₂] at hl₁
          cases hl₁
          have hw' := hw
          rw [hproj] at hw'
          obtain ⟨υs', hrQ'⟩ := Write.adt_prefix hw' hrQ
          exact .inr (.inr (.inr ⟨Q_f, e, S, Tau, n', αs', τs', υs', ηs', ζ', φ', hproj, hrQ',
            .inl hη⟩))
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, ℓ, α₀, α, τ_p, v_c,
      vis, β₀, β, τ_f, τs_l, f', -, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, rfl⟩ := id hR
    have hw : Write root (Q ++ .field k :: P)
        (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl rfl hwP) hwK
    have hxS : ∀ e Y, ¬ (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).FoldedSpineAlong
        (e :: Y) := fun e Y hs => by simp [Value.FoldedSpineAlong] at hs
    have hrW : Read root (Q ++ .field k :: P) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
      hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl hrc)
    refine hgen (.inr (.inr (.inl hR))) hout hC hNS hRO hget hw hrW
      (fun hx => by simp [Value.HoldsLiveRes] at hx) ⟨Q, P, k, T, n, _, τs, vs, ηs, ζ, φ, rfl, hrK⟩
      fun _ _ a hl _ hWP => ?_
    obtain ⟨T', rfl⟩ := hWP
    cases T' with
    | nil =>
        rw [List.append_nil] at hl ⊢
        refine .inr ⟨rfl, ?_, fun hL => hL.write_at_m1w3 hw hrW
          ⟨fun _ _ => by simp [Value.childAt], fun _ hn => absurd trivial hn⟩
          (fun hx => by simp [Value.HoldsLiveRes] at hx), Value.resLoan_flip_childAt_m8w3⟩
        rcases hl with hh | hs
        · obtain ⟨m, hrm, hm⟩ := hh.split_tuD
          obtain rfl := Read.det hrm hw.readback
          exact absurd hm (Value.not_hardLoanAt_tuD
            (Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ h => by cases h)) (Value.not_isLiveRes_of_noSpine_tuD hxS) a)
        · obtain ⟨m, hm, hsm⟩ := Value.softLoanAt_iff.mp hs
          obtain rfl := Read.det hm hw.readback
          change α₀ = a at hsm
          subst hsm
          exact .inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, hrW, .inl rfl⟩)
    | cons e Y =>
        exact .inl (.inl fun hs => hxS e Y
          (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2))
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, N, α', β', τ_p',
      τ_c', X, f', -, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, rfl⟩ := id hA
    have hw : Write root (Q ++ .field k :: P) (.activatedResLoan α' τ_p' τ_c' β' X N) out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl rfl hwP) hwK
    refine hgen (.inr (.inr (.inr hA))) hout hC hNS hRO hget hw
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl hrN))
      (fun hx => by simp [Value.HoldsLiveRes] at hx) ⟨Q, P, k, T, n, _, τs, vs, ηs, ζ, φ, rfl, hrK⟩
      fun _ P' a hl _ hWP => .inl ?_
    obtain ⟨T', rfl⟩ := hWP
    cases T' with
    | nil =>
        rw [List.append_nil] at hl
        refine absurd hl (Value.not_landSubjectAt_m1w3 hw.readback
          (Value.not_hardLoanAt_tuD
            (Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ h => by cases h))
            (show ¬ (Value.activatedResLoan α' τ_p' τ_c' β' X N).IsLiveRes from fun h => h) a)
          fun hs => by simp [Value.SoftNode] at hs)
    | cons e R =>
        obtain ⟨m, hrm, -⟩ := Value.LandSubjectAt.split_tuD hl
        obtain ⟨a', hra, hrest⟩ := Read.split (π₀ := Q ++ .field k :: P) hrm
        obtain rfl := Read.det hra hw.readback
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrest
        cases e with
        | loan => exact .inr (.inr (.inl ⟨_, R, _, rfl, hw.readback, .inr ⟨_, _, _, _, _, _, rfl⟩⟩))
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-! ### The promise half of `Env.P3DNext` across a leaf (round m1) -/

/-- The content of a borrow read at `S` reads, at `Y`, the node read at `S ++ deref :: Y`. -/
theorem Read.content_m1w3 {out w' x : Value} {S Y : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} (hm : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hr : Read out (S ++ .deref :: Y) x) : Read w' Y x := by
  obtain ⟨m, hrm, hrest⟩ := Read.split hr
  obtain rfl := Read.det hrm hm
  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrest
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  exact hrc

/-- **No exposed borrow at or below a written node that is no borrow and has no folded spine
    below it.** -/
theorem Value.not_exposedMB_noSpine_m1w3 {root' x : Value} {W S : PathElems}
    (hrx : Read root' W x) (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxMB : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) (hWS : W <+: S) :
    ¬ root'.ExposedMB D S := by
  obtain ⟨T, rfl⟩ := hWS
  cases T with
  | nil =>
      rw [List.append_nil] at hm
      exact (hxMB _ _ _ _ _ _ (Read.det hm hrx).symm).elim
  | cons e Y => exact fun he => hxS e Y ((Value.FoldedSpineAlong.append_iff_tuD hrx).mp he.1).2

/-- **A subject at or below a written node with no folded spine below it is promise-landed**,
    given the node's own subject is (`hat`): strictly below, it is off the content's spine. -/
theorem Value.PromiseLanded.atOrBelow_noSpine_m1w3 {E : Env} {root w' x : Value}
    {S Y T : PathElems} {τ_p : BC.Ty} {a : Lifetime} (hrY : Read w' Y x)
    (hxS : ∀ e Z, ¬ x.FoldedSpineAlong (e :: Z))
    (hat : w'.LandSubjectAt Y a → Value.PromiseLanded D E root S w' τ_p Y a)
    (hl : w'.LandSubjectAt (Y ++ T) a) : Value.PromiseLanded D E root S w' τ_p (Y ++ T) a := by
  cases T with
  | nil =>
      rw [List.append_nil] at hl ⊢
      exact hat hl
  | cons e Z => exact .inr (.inl fun hs => hxS e Z ((Value.FoldedSpineAlong.append_iff_tuD hrY).mp hs).2)

/-- **The promise half of `Env.P3DNext` across a leaf of the walk** (round m1;
    TCP-S row W of `reports/bc3-design-k11.md` §3.1): `Env.TrackedCrossPromiseNext.update_m1w3`
    at the written binding with `Value.promiseNext_back_m1w3`. No exposed borrow lies at or below
    the leaf (a ⊥ or VML has no folded spine below it, an ARL's content is activated). A subject
    at or below the leaf in an exposed borrow's content is promise-landed: below a ⊥ or VML off
    the content's spine (a ⊥, VML or `RL(false)`), below an ARL in its activated content; at a
    VML, its `ρ` is tracked out
    (`hΦ`) or hidden by an enclosing fold (the hiding-chain disjunct). Any other subject is the
    source's, its pending site kept unless the leaf is inside the site's node
    (`Env.WalkOpen.leafInPendingSite_m2w3`). At a de-reservation's `RL(false)`, the soft subject is the
    source's `RL(true)` of the same lifetime, its promise landing kept by a write of the same head
    (`Value.PromiseLanded.write_at_m1w3`). -/
theorem Env.TrackedCrossPromiseNext.leaf_m1w3 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hwpark : Env.WalkParked_m132D D)
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (h : Env.PostWalkStepB D Δ Γ Tr Ω Ω' ∨ Env.PostWalkStepV D Δ Γ Tr Ω Ω' ∨
      Env.PostWalkStepR D Δ Γ Tr Ω Ω' ∨ Env.PostWalkStepA D Δ Γ Tr Ω Ω')
    (hout : Ω'.outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx} {L Φ : Nat → Finset Lifetime}
    (htcp : Env.TrackedCrossPromiseNext D Δ Γh L Φ Ω) (hΦ : ∀ k a, a ∈ Γ.frozen → a ∈ Φ k)
    (hC : Env.ChainSubTuD Ω Ω') (hNS : Env.WalkNoSiteAbove D Δ Γ Ω Ω')
    (hRO : Env.WalkRealizeOk D Δ Γ Ω Ω') (hΓh : Γh = Env.hctx Γ Ω) :
    Env.TrackedCrossPromiseNext D Δ Γh L Φ Ω' := by
  have hgen : ∀ {i : Nat} {b : Binder} {root out x u : Value} {W : PathElems},
      (Env.PostWalkStepB D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepV D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepR D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepA D Δ Γ Tr Ω (Ω.update i out)) →
      (Ω.update i out).outFrames ≠ Ω.outFrames → Env.ChainSubTuD Ω (Ω.update i out) →
      Env.WalkNoSiteAbove D Δ Γ Ω (Ω.update i out) →
      Env.WalkRealizeOk D Δ Γ Ω (Ω.update i out) →
      Ω.bindings[i]? = some (b, root) → Write root W x out → Read root W u → ¬ x.HoldsLiveRes →
      (∃ (Q_K P' : PathElems) (k' : Nat) (T' : String) (n' : Nat) (hd' : Option AdtHeader)
        (τs' : List BC.Ty) (vs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime)
        (φ' : Bool), W = Q_K ++ .field k' :: P' ∧
          Read root Q_K (.adt T' n' false hd' τs' vs' ηs' ζ' φ')) →
      (∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w' : Value), W <+: S → Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
        ¬ out.ExposedMB D S) →
      (∀ (k : Nat) (S Y T : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w w' : Value) (a : Lifetime), W = S ++ .deref :: Y →
        Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → Write w Y x w' → Read w Y u →
        w'.LandSubjectAt (Y ++ T) a → a ∉ Φ k →
        Value.PromiseLanded D Ω out S w' τ_p (Y ++ T) a ∨
          (T = [] ∧ w.LandSubjectAt Y a ∧
            (Value.PromiseLanded D Ω root S w τ_p Y a →
              Value.PromiseLanded D Ω out S w' τ_p Y a) ∧
            ∀ e, x.childAt e = u.childAt e)) →
      Env.TrackedCrossPromiseNext D Δ Γh L Φ (Ω.update i out) := by
    intro i b root out x u W hs ho hC' hNS' hRO' hget hw hr hxH hK habove hat
    refine htcp.update_m1w3 hget (fun k S ℓ α₀ α τ_p_0 τ_p w' X a hm he hl ha => ?_) hC'
    rcases Value.promiseNext_back_m1w3 (Γh := Γh) (G := (· ∉ Φ k)) hw hr hxH habove (hat k) hm
        he hl ha with hp | ⟨w, hmr, he₀, hl₀, hlift, hpend⟩
    · exact .inl (.inl hp)
    · refine .inr ⟨w, hmr, he₀, hl₀, hlift, fun hP => ?_⟩
      rcases hpend hP with hP' | hin | ⟨rfl, hsite, hsame⟩
      · exact .inr hP'
      · exact .inr (Env.WalkOpen.leafInPendingSite_m2w3 hwpark (.inl hs) hNS' ho hΓh hget hw hr hxH hK hin)
      · exact hRO'.promise_m8w3 hΓh hget hw hr hsame hsite hmr he₀ hl₀ hlift
          fun hf => ha (hΦ k a hf)
  rcases h with hB | hV | hR | hA
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, c, τ_b, f', -, hget,
      -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := id hB
    have hw : Write root (Q ++ .field k :: P) (.bot (some c) τ_b) out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl rfl hwP) hwK
    have hxS : ∀ e Y, ¬ (Value.bot (some c) τ_b).FoldedSpineAlong (e :: Y) := fun _ _ =>
      Value.not_foldedSpineAlong_of_childAt_tuD Value.bot_deadEnd_tuD
    refine hgen (.inl hB) hout hC hNS hRO hget hw
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl hrc))
      (fun hx => by simp [Value.HoldsLiveRes] at hx) ⟨Q, P, k, T, n, _, τs, vs, ηs, ζ, φ, rfl, hrK⟩
      (fun _ _ _ _ _ _ _ hWS hm => Value.not_exposedMB_noSpine_m1w3 hw.readback hxS
        (fun _ _ _ _ _ _ he => by cases he) hm hWS)
      fun _ S Y _ _ _ _ _ _ _ _ a hW hm _ _ hl _ => ?_
    have hrY := Read.content_m1w3 hm (hW ▸ hw.readback)
    exact .inl (Value.PromiseLanded.atOrBelow_noSpine_m1w3 hrY hxS (fun hl' => absurd hl'
      (Value.not_landSubjectAt_m1w3 hrY (Value.not_hardLoanAt_tuD Value.bot_not_loanAt_tuD
        (Value.not_isLiveRes_of_noSpine_tuD hxS) a) fun hs => by simp [Value.SoftNode] at hs))
      hl)
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, N, ρ, τ_N, f', -,
      hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, hρ, -, rfl⟩ := id hV
    have hw : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl rfl hwP) hwK
    have hxS : ∀ e Y, ¬ (Value.virtualMutLoan ρ ρ N τ_N []).FoldedSpineAlong (e :: Y) :=
      fun _ _ => Value.virtualMutLoan_not_spine_ws
    refine hgen (.inr (.inl hV)) hout hC hNS hRO hget hw
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl hrN))
      (fun hx => by simp [Value.HoldsLiveRes] at hx) ⟨Q, P, k, T, n, _, τs, vs, ηs, ζ, φ, rfl, hrK⟩
      (fun _ _ _ _ _ _ _ hWS hm => Value.not_exposedMB_noSpine_m1w3 hw.readback hxS
        (fun _ _ _ _ _ _ he => by cases he) hm hWS)
      fun k' S Y _ _ _ _ _ _ _ _ a hW hm _ _ hl hn => ?_
    have hrY := Read.content_m1w3 hm (hW ▸ hw.readback)
    refine .inl (Value.PromiseLanded.atOrBelow_noSpine_m1w3 hrY hxS (fun hl' => ?_) hl)
    obtain ⟨m, hrm, hm'⟩ := Value.LandSubjectAt.split_tuD hl'
    obtain rfl := Read.det hrm hrY
    have hα : a = ρ := by
      rcases hm' with ((⟨vis, ℓ, a', τ_f, τs', hr'⟩ | ⟨a', v, τ_f, τs', hr'⟩) |
          ⟨ℓ, a₀, a', τ_p, v_c, vis, β₀, β, τ_f, τs', hr', -⟩) | hs
      · cases Read.det hr' (.base rfl rfl)
      · cases Read.det hr' (.base rfl rfl)
        rfl
      · cases Read.det hr' (.base rfl rfl)
      · obtain ⟨m', hm'', hsm⟩ := Value.softLoanAt_iff.mp hs
        obtain rfl := Read.det hm'' (.base rfl rfl)
        simp [Value.SoftNode] at hsm
    subst hα
    rcases hρ with hρf | ⟨-, π_f, e, S', Tau, n', αs', τs', υs, ηs', ζ', φ', hpos, hproj, hrf, hη⟩
    · exact absurd (hΦ k' a hρf) hn
    · obtain ⟨p_f, Q_f⟩ := π_f
      change p_f = i at hpos
      change Q ++ .field k :: P = Q_f ++ e :: S' at hproj
      subst hpos
      cases hrf with
      | base hl₁ hrQ =>
          have hl₂ : Ω.lookup p_f = some root := by simp [Env.lookup, hget]
          rw [hl₂] at hl₁
          cases hl₁
          have hw' := hw
          rw [hproj] at hw'
          obtain ⟨υs', hrQ'⟩ := Write.adt_prefix hw' hrQ
          exact .inr (.inr (.inr (.inr ⟨Q_f, e, S', Tau, n', αs', τs', υs', ηs', ζ', φ',
            hW.symm.trans hproj, hrQ', .inl hη⟩)))
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, ℓ, α₀, α, τ_p, v_c,
      vis, β₀, β, τ_f, τs_l, f', -, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, rfl⟩ := id hR
    have hw : Write root (Q ++ .field k :: P)
        (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl rfl hwP) hwK
    have hxS : ∀ e Y, ¬ (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).FoldedSpineAlong
        (e :: Y) := fun e Y hs => by simp [Value.FoldedSpineAlong] at hs
    have hrW : Read root (Q ++ .field k :: P) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
      hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl hrc)
    refine hgen (.inr (.inr (.inl hR))) hout hC hNS hRO hget hw hrW
      (fun hx => by simp [Value.HoldsLiveRes] at hx) ⟨Q, P, k, T, n, _, τs, vs, ηs, ζ, φ, rfl, hrK⟩
      (fun _ _ _ _ _ _ _ hWS hm => Value.not_exposedMB_noSpine_m1w3 hw.readback hxS
        (fun _ _ _ _ _ _ he => by cases he) hm hWS)
      fun _ S Y T' _ _ _ _ _ w _ a hW hm hwY hrY hl _ => ?_
    have hrY' := Read.content_m1w3 hm (hW ▸ hw.readback)
    cases T' with
    | nil =>
        rw [List.append_nil] at hl ⊢
        refine .inr ⟨rfl, ?_, fun hp => hp.write_at_m1w3 (hW ▸ hw) hwY hrY
          ⟨fun _ _ => by simp [Value.childAt], fun _ hn => absurd trivial hn⟩
          (fun hx => by simp [Value.HoldsLiveRes] at hx), Value.resLoan_flip_childAt_m8w3⟩
        rcases hl with hh | hs
        · obtain ⟨m, hrm, hm'⟩ := hh.split_tuD
          obtain rfl := Read.det hrm hrY'
          exact absurd hm' (Value.not_hardLoanAt_tuD
            (Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ h => by cases h)) (Value.not_isLiveRes_of_noSpine_tuD hxS) a)
        · obtain ⟨m, hm', hsm⟩ := Value.softLoanAt_iff.mp hs
          obtain rfl := Read.det hm' hrY'
          change α₀ = a at hsm
          subst hsm
          exact .inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, hrY, .inl rfl⟩)
    | cons e Z =>
        exact .inl (.inr (.inl fun hs => hxS e Z
          ((Value.FoldedSpineAlong.append_iff_tuD hrY').mp hs).2))
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, N, α', β', τ_p',
      τ_c', X, f', -, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, rfl⟩ := id hA
    have hw : Write root (Q ++ .field k :: P) (.activatedResLoan α' τ_p' τ_c' β' X N) out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl rfl hwP) hwK
    have hloan : ∀ {v y : Value} {Z : PathElems} {e : PathElem} {Z' : PathElems},
        Read v Z (.activatedResLoan α' τ_p' τ_c' β' X N) → Read v (Z ++ e :: Z') y →
        v.InArlArbContent (Z ++ e :: Z') := fun {v y Z e Z'} hrZ hry => by
      obtain ⟨a', hra, hrest⟩ := Read.split hry
      obtain rfl := Read.det hra hrZ
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrest
      cases e with
      | loan => exact ⟨_, _, _, rfl, hrZ, .inr ⟨_, _, _, _, _, _, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
    have hnot : ∀ {v : Value} {Z : PathElems} {a : Lifetime},
        Read v Z (.activatedResLoan α' τ_p' τ_c' β' X N) → ¬ v.LandSubjectAt Z a :=
      fun hrZ => Value.not_landSubjectAt_m1w3 hrZ
        (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))
          (show ¬ (Value.activatedResLoan α' τ_p' τ_c' β' X N).IsLiveRes from fun h => h) _)
        fun hs => by simp [Value.SoftNode] at hs
    refine hgen (.inr (.inr (.inr hA))) hout hC hNS hRO hget hw
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl hrN))
      (fun hx => by simp [Value.HoldsLiveRes] at hx) ⟨Q, P, k, T, n, _, τs, vs, ηs, ζ, φ, rfl, hrK⟩
      (fun S _ _ _ _ _ _ hWS hm he => ?_) fun _ S Y T' _ _ _ _ _ _ _ a hW hm _ _ hl _ => ?_
    · obtain ⟨T', rfl⟩ := hWS
      cases T' with
      | nil =>
          rw [List.append_nil] at hm
          cases Read.det hm hw.readback
      | cons e Y => exact he.2.2 (hloan hw.readback hm)
    · have hrY := Read.content_m1w3 hm (hW ▸ hw.readback)
      cases T' with
      | nil =>
          rw [List.append_nil] at hl
          exact absurd hl (hnot hrY)
      | cons e Z =>
          obtain ⟨m, hrm, -⟩ := Value.LandSubjectAt.split_tuD hl
          exact .inl (.inr (.inr (.inr (.inl (hloan hrY hrm)))))

/-- **A chain of the walk keeps P3D along the walk, off its written node** (round m3, w3; the
    split of the former residue `walkP3DRest`): `Env.OuterLoansLandedDNext.update_m3w3` and
    `Env.TrackedCrossPromiseNext.update_m1w3` at the written binding. A subject or exposed borrow
    not at or below the raised node is the old value's (`Value.LandSubjectAt.next_back_m1w3`,
    `Value.promiseNext_back_off_m3w3`), its landing and pending site carried, unless the raised
    node lies strictly inside the site's node (`Env.WalkOpen.chainInPendingSite_m3w3`). The
    subjects and exposed borrows at or below the raised node: round m5 (Route B), ABS′
    (`Value.AbsAt.cases_m5w3`) from its hypotheses, owed by `Env.WalkParked_m132D.raiseSubjectAbs`,
    `raiseBorrowAbs`, `raiseSubjectPromiseAbs` (round m6: a site at the subject's own node counts
    as pending, `Value.BelowPendingSite` being "at or below"); the raised node written at a pending
    site's node holding a promise subject is the step's premise `Env.WalkRealizeOk` (round m8,
    `Env.WalkRealizeOk.promise_m8w3`). -/
theorem Env.P3DNext.chain_m3w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    (hwpark : Env.WalkParked_m132D D)
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hCh : Env.PostWalkStepC D Δ Γ Tr Ω Ω' fun _ _ _ => True)
    (hout : Ω'.outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx} {L Φ : Nat → Finset Lifetime}
    (hP3 : Env.P3DNext D Δ Γh L Φ Ω) (hΦ : ∀ k a, a ∈ Γ.frozen → a ∈ Φ k)
    (hC : Env.ChainSubTuD Ω Ω') (hNS : Env.WalkNoSiteAbove D Δ Γ Ω Ω')
    (hRO : Env.WalkRealizeOk D Δ Γ Ω Ω') (hΓh : Γh = Env.hctx Γ Ω) : Env.P3DNext D Δ Γh L Φ Ω' := by
  obtain ⟨i, root, out, W, u, x, rfl, hc⟩ := hCh.at_m3w3
  obtain ⟨⟨xn, hget⟩, hw, hr, hxH⟩ := hc.facts_m3w3
  have hxH' : x.HoldsLiveRes → ∀ n, Read root W n → n.HoldsLiveRes := fun hx => absurd hx hxH
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hnx : ∀ {v : Value} {Y : PathElems} {a : Lifetime}, Read v Y x → ¬ v.LandSubjectAt Y a := by
    obtain ⟨xn, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₁, f', c, lf, -, -, -, -, -, -, -,
      -, -, -, -, hRW, -⟩ := id hc
    obtain ⟨T', n', hd', τs', vs', ηs', ζ', φ', rfl⟩ := hRW.isAdt_m8w3
    exact fun hrx => Value.not_landSubjectAt_m1w3 hrx
      (Value.not_hardLoanAt_tuD
        (Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))
        (show ¬ (Value.adt T' n' false hd' τs' vs' ηs' ζ' φ').IsLiveRes from fun h => h) _)
      fun hs => by simp [Value.SoftNode] at hs
  refine ⟨hP3.1.update_m1w3 hget (fun k S ℓ α₀ α τ_p_0 τ_p w' X a hm he hl ha => ?_) hC,
    hP3.2.update_m3w3 hget (fun k P α₀ hl hn => ?_) hC⟩
  · by_cases hWS : W <+: S
    · rcases hwpark.raiseBorrowAbs hc hinv hout hP3 hΦ hWS hm he hl ha with
        hp | hA
      · exact .inl (.inl hp)
      rcases hA.cases_m5w3 hD with hb | hb
      · exact .inl (.inl (.inr (.inr (.inl hb))))
      · exact .inl (.inr (hb.lift_mutBorrow_m5w3 hm he.1))
    rcases Value.promiseNext_back_off_m3w3 (Γh := Γh) (G := (· ∉ Φ k)) (R := False) hw hr hxH
        (fun S' Y T ℓ' α₀' α' τ₀' τ' w₀ w₁ a' hWS' hm' he' hww hrY hl' ha' => by
          rcases hwpark.raiseSubjectPromiseAbs hc hinv hout hP3 hΦ hWS' hm' he' hww hrY hl' ha' with
            hq | hA
          · refine hq.imp_right fun ⟨hT, h₂, h₃⟩ => ⟨hT, h₂, h₃, ?_⟩
            subst hT
            rw [List.append_nil] at hl'
            exact hnx hww.readback hl'
          rcases hA.cases_m5w3 hD with hb | hb
          · exact .inl (.inl (.inr (.inr (.inl hb))))
          · exact .inl (.inr (hb.lift_mutBorrow_m5w3 hm' he'.1)))
        hWS hm he hl ha with hp | ⟨w, hmr, he₀, hl₀, hlift, hpend⟩
    · exact .inl hp
    · refine .inr ⟨w, hmr, he₀, hl₀, hlift, fun hP => ?_⟩
      rcases hpend hP with hP' | hin | ⟨rfl, -, hF⟩
      · exact .inr hP'
      · exact .inr (Env.WalkOpen.chainInPendingSite_m3w3 hwpark hc hNS hout hΓh hin)
      · exact hF.elim
  · by_cases hWP : W <+: P
    · rcases hwpark.raiseSubjectAbs hc hinv hout hP3 hΦ hWP hl hn with
        hL | hA
      · exact .inl (.inl hL)
      rcases hA.cases_m5w3 hD with hb | hb
      · exact .inl (.inl (.inr (.inl hb)))
      · exact .inl (.inr hb)
    rcases Value.LandSubjectAt.next_back_m1w3 (Γh := Γh) (E := Ω) (R := False) hw hr hxH'
        (fun h' => absurd h' hWP) hl with hL | ⟨hl₀, hlift, hpend⟩
    · exact .inl (.inl hL)
    · refine .inr ⟨hl₀, hlift, fun hP => ?_⟩
      rcases hpend hP with hP' | hin | ⟨rfl, -⟩
      · exact .inr hP'
      · exact .inr (Env.WalkOpen.chainInPendingSite_m3w3 hwpark hc hNS hout hΓh hin)
      · exact absurd List.prefix_rfl hWP

/-- **P3D along the walk across a DEAD-RIGHT-F step in an outer frame** (round m17, w3; the
    former residue `Env.WalkOpen.deadRightP3D`). The dead borrow `DMB(β, …, some C)` written at
    `W` is no landing subject (no hard loan, no soft node) and no folded spine enters it (its only
    child is entered by `.bot`), so every subject and promise subject at or below `W` is landed,
    as below a ⊥ leaf; no borrow at or below `W` is exposed. A subject off `W` is the source's,
    its pending site kept (`Value.LandSubjectAt.next_back_m1w3`, `Value.promiseNext_back_m1w3`)
    unless the write is strictly inside the site's node: R-SITEKEEP
    (`Env.WalkOpen.leafInPendingSite_m2w3`, with the step's walk order). The site at `W` itself
    keeps no children (the dead borrow's `.bot` child is not `C`'s). -/
theorem Env.P3DNext.deadRight_m17w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwpark : Env.WalkParked_m132D D)
    (h : Env.PostWalkStepDR D Δ Γ Ω Ω') (hNS : Env.WalkNoSiteAbove D Δ Γ Ω Ω')
    (hout : Ω'.outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx} {L Φ : Nat → Finset Lifetime}
    (hP3 : Env.P3DNext D Δ Γh L Φ Ω) (hC : Env.ChainSubTuD Ω Ω') (hΓh : Γh = Env.hctx Γ Ω) :
    Env.P3DNext D Δ Γh L Φ Ω' := by
  have hDR := h
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p,
    w, β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrN, hwP, -, -, -, -, -, rfl⟩ := h
  have hw : Write root (Q ++ .field k :: P) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hr : Read root (Q ++ .field k :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hxc : ∀ e c, (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).childAt e = some c → e = .bot := by
    intro e c hc
    cases e with
    | bot => rfl
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  have hxS : ∀ e Y, ¬ (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).FoldedSpineAlong (e :: Y) := fun _ _ =>
    Value.not_foldedSpineAlong_of_childAt_tuD hxc
  have hxH : ¬ (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).HoldsLiveRes := by
    simp [Value.HoldsLiveRes]
  have hnsub : ∀ {v : Value} {Y : PathElems} {a : Lifetime}, Read v Y (.deadMutBorrow β τ'_p
      τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) → ¬ v.LandSubjectAt Y a :=
    fun hrx => Value.not_landSubjectAt_m1w3 hrx
      (Value.not_hardLoanAt_tuD
        (Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))
        (Value.not_isLiveRes_of_noSpine_tuD hxS) _)
      fun hs => by simp [Value.SoftNode] at hs
  have hns : ¬ ∀ e, (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).childAt e =
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).childAt e := fun hsame => by
    have := hsame .bot
    simp [Value.childAt] at this
  have hK : ∃ (Q_K P' : PathElems) (k' : Nat) (T' : String) (n' : Nat) (hd' : Option AdtHeader)
      (τs' : List BC.Ty) (vs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime)
      (φ' : Bool), Q ++ .field k :: P = Q_K ++ .field k' :: P' ∧
        Read root Q_K (.adt T' n' false hd' τs' vs' ηs' ζ' φ') :=
    ⟨Q, P, k, T, n, _, τs, vs, ηs, none, φ, rfl, hrK⟩
  refine ⟨hP3.1.update_m1w3 hget (fun d S ℓ' α₀' α' τ₀' τ' w' X a hm he hl ha => ?_) hC,
    hP3.2.update_m1w3 hget (fun d P' a hl hn => ?_) hC⟩
  · rcases Value.promiseNext_back_m1w3 (Γh := Γh) (G := (· ∉ Φ d)) hw hr hxH
        (fun _ _ _ _ _ _ _ hWS hm' => Value.not_exposedMB_noSpine_m1w3 hw.readback hxS
          (fun _ _ _ _ _ _ he => by cases he) hm' hWS)
        (fun S' Y _ _ _ _ _ _ _ _ _ hW hm' _ _ hl' _ => .inl
          (Value.PromiseLanded.atOrBelow_noSpine_m1w3 (Read.content_m1w3 hm' (hW ▸ hw.readback))
            hxS (fun hl'' => absurd hl'' (hnsub (Read.content_m1w3 hm' (hW ▸ hw.readback))))
            hl'))
        hm he hl ha with hp | ⟨w₀, hmr, he₀, hl₀, hlift, hpend⟩
    · exact .inl (.inl hp)
    · refine .inr ⟨w₀, hmr, he₀, hl₀, hlift, fun hP => ?_⟩
      rcases hpend hP with hP' | hin | ⟨-, -, hsame⟩
      · exact .inr hP'
      · exact .inr (Env.WalkOpen.leafInPendingSite_m2w3 hwpark (Tr := fun _ _ => True) (.inr hDR) hNS
          hout hΓh hget hw hr hxH hK hin)
      · exact absurd hsame hns
  · rcases Value.LandSubjectAt.next_back_m1w3 (Γh := Γh) (E := Ω) (R := False) hw hr
        (fun hx => absurd hx hxH)
        (fun hWP => .inl (Value.LandedAt.atOrBelow_noSpine_m1w3 hw.readback hxS
          (fun hl' => absurd hl' (hnsub hw.readback)) hl hWP)) hl with hL | ⟨hl₀, hlift, hpend⟩
    · exact .inl hL
    · refine .inr ⟨hl₀, hlift, fun hP => ?_⟩
      rcases hpend hP with hP' | hin | ⟨-, -, hF⟩
      · exact .inr hP'
      · exact .inr (Env.WalkOpen.leafInPendingSite_m2w3 hwpark (Tr := fun _ _ => True) (.inr hDR) hNS
          hout hΓh hget hw hr hxH hK hin)
      · exact hF.elim

/-- **A walk step keeps P3D along the walk** (round 59, K11″ D8, K-WALK): `Env.P3DNext`, each
    subject landed or below a pending realization site. A step keeping the frames below the
    current one keeps it by `Env.P3DNext.of_outFrames_eq` (round m1; the step keeps the anchor
    chains, `hC`). In an outer frame: chains are `Env.P3DNext.chain_m3w3`; the leaves (⊥, VML,
    de-reservation, ARL) are proved (round m1, `Env.TrackedCrossPromiseNext.leaf_m1w3`,
    `Env.OuterLoansLandedDNext.leaf_m1w3`) up to `Env.WalkOpen.leafInPendingSite_m2w3`; a
    DEAD-RIGHT-F step there (round m15; round m17, the former residue `deadRightP3D`) by
    `Env.P3DNext.deadRight_m17w3`, up to the same. The TU-D proofs
    above serve the TU-D-threaded exit pass. Round m136D: on the ordered step
    `Env.PostWalkStepOrd_m136D` (the walk order is no longer part of `Env.PostWalkStep`). -/
theorem Env.PostWalkStep.p3DNext {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    (hwpark : Env.WalkParked_m132D D)
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.PostWalkStepOrd_m136D D Δ Γ Tr Ω Ω')
    {Γh : BC.LftCtx} {L Φ : Nat → Finset Lifetime} (hP3 : Env.P3DNext D Δ Γh L Φ Ω)
    (hΦ : ∀ k a, a ∈ Γ.frozen → a ∈ Φ k) (hC : Env.ChainSubTuD Ω Ω')
    (hΓh : Γh = Env.hctx Γ Ω) : Env.P3DNext D Δ Γh L Φ Ω' := by
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · exact hP3.of_outFrames_eq hout hC
  rcases h with ⟨h, hNS, hRO⟩ | ⟨hDR, hNS⟩
  swap
  · exact hP3.deadRight_m17w3 hwpark hDR.toDR hNS hout hC hΓh
  rcases h.kinds with hB | hV | hCh | hR | hA
  · exact ⟨hP3.1.leaf_m1w3 hwpark (.inl hB) hout hΦ hC hNS hRO hΓh,
      hP3.2.leaf_m1w3 hwpark (.inl hB) hout hΦ hC hNS hRO hΓh⟩
  · exact ⟨hP3.1.leaf_m1w3 hwpark (.inr (.inl hV)) hout hΦ hC hNS hRO hΓh,
      hP3.2.leaf_m1w3 hwpark (.inr (.inl hV)) hout hΦ hC hNS hRO hΓh⟩
  · exact hP3.chain_m3w3 hwpark hinv hCh hout hΦ hC hNS hRO hΓh
  · exact ⟨hP3.1.leaf_m1w3 hwpark (.inr (.inr (.inl hR))) hout hΦ hC hNS hRO hΓh,
      hP3.2.leaf_m1w3 hwpark (.inr (.inr (.inl hR))) hout hΦ hC hNS hRO hΓh⟩
  · exact ⟨hP3.1.leaf_m1w3 hwpark (.inr (.inr (.inr hA))) hout hΦ hC hNS hRO hΓh,
      hP3.2.leaf_m1w3 hwpark (.inr (.inr (.inr hA))) hout hΦ hC hNS hRO hΓh⟩

/-! ### A raise is the leaf's write followed by header writes (round 44) -/

/-- **The decomposition of a raise** (`Cleanup/HeaderRaise.lean`'s reduction): the raised value is
    the leaf node written at the walk's path, followed by header writes at the raised folds. -/
theorem Value.RaiseWrap.hdrChain {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    ∃ K'', Write K P (lf.node c) K'' ∧ Value.HdrChain K'' K' := by
  induction h with
  | @leafBot _ T n αs θ τs τs' vs ηs ζ φ k hk P c f' τ_b _ _ _ _ _ _ _ hwP =>
      refine ⟨.adt T n false (some (αs, θ)) τs (vs.set k f') ηs ζ φ,
        Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, ?_⟩
      exact .step (.base rfl rfl) ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ (.base rfl rfl) (.refl _)
  | @leafVml _ T n αs θ τs τs' vs ηs ζ φ k hk P N f' ρ τ_N _ _ _ _ _ _ hwP =>
      refine ⟨.adt T n false (some (αs, θ)) τs (vs.set k f') ηs ζ φ,
        Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, ?_⟩
      exact .step (.base rfl rfl) ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ (.base rfl rfl) (.refl _)
  | @leafRes _ T n αs θ τs τs' vs ηs ζ φ k hk P f' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwP =>
      refine ⟨.adt T n false (some (αs, θ)) τs (vs.set k f') ηs ζ φ,
        Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, ?_⟩
      exact .step (.base rfl rfl) ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ (.base rfl rfl) (.refl _)
  | @leafArl _ T n αs θ τs τs' vs ηs ζ φ k hk P N f' _ _ _ _ _ _ _ _ _ _ _ hwP =>
      refine ⟨.adt T n false (some (αs, θ)) τs (vs.set k f') ηs ζ φ,
        Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, ?_⟩
      exact .step (.base rfl rfl) ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ (.base rfl rfl) (.refl _)
  | @step _ T n αs θ τs τs' vs ηs ζ φ k hk R P₁ K₁ K₁' f' c lf _ _ _ _ _ hrK₁ _ hwR _ _ ih =>
      obtain ⟨K₁'', hw₁, hch₁⟩ := ih
      obtain ⟨f'', hf''⟩ := read_write_exists hrK₁ K₁''
      have hkc : (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).childAt (.field k) =
          some vs[k] := by simp [Value.childAt, hk]
      refine ⟨.adt T n false (some (αs, θ)) τs (vs.set k f'') ηs ζ φ,
        Write.of_cons_tuD hkc (Write.append hrK₁ hw₁ hf''), ?_⟩
      have hkc'' : (Value.adt T n false (some (αs, θ)) τs (vs.set k f'') ηs ζ φ).childAt
          (.field k) = some f'' := by simp [Value.childAt, hk]
      have hmid : Value.HdrChain (.adt T n false (some (αs, θ)) τs (vs.set k f'') ηs ζ φ)
          (.adt T n false (some (αs, θ)) τs (vs.set k f') ηs ζ φ) := by
        have hw := Write.of_cons_tuD hkc'' (Write.overwrite hf'' hwR)
        simp only [Value.setChildTuD, List.set_set] at hw
        exact hch₁.lift (Read.cons_iff.mpr ⟨f'', hkc'', hf''.readback⟩) hw
      exact hmid.trans
        (.step (.base rfl rfl) ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ (.base rfl rfl) (.refl _))

end BorrowCheck.LLBCA

end
