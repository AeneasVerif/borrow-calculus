module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LandingSite
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LandingSiteAbs
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite

/-!
# P3D along the post-phase walk: landed, or below a pending realization site (K11″ D8)

`reports/bc3-design-k11.md` §K″1 (D8), with the repair C9 of `reports/bc3-atk-k11c.md`. Along the
post-phase walk a landing subject of an outer binding is landed **or** lies strictly below a
realization site the walk owes next (R-RAISE: "landed or realized next", w3 r49 note 1): a
RightForget site, an activation site or a Dead-Right site of F6″ D4 (`Value.LandedOrSite`'s
2nd–4th disjuncts, `Value.SiteAt`) read from a type anchor above it (`Value.PendingSite`). The walk
carries `Env.P3DNext` (the K11 form `Env.P3DK` with each conclusion so relaxed); full `Env.P3DK` is
recovered at the walk's end by `Env.P3DNext.done_m8w3` from `Env.NoPendingSubject` — no subject
still below a pending RightForget or activation site — and `Env.DeadSitesLanded` (round m8).
Per C9 the former is quantified over the subjects only (a global "no pending site" is FALSE: a
RightForget site over a loan-free node persists), so `done` is immediate and the content moves
to the walk's progress obligation (`Env.ProgressOpen`). These definitions are the K-DEF items
`PendingSite`/`P3DNext` (§K″5 row 1), placed here as w3's walk-side copies.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (K″ D8): **a realization site at `Q`** of the value `f` typed by `τ`: the 2nd–4th
    disjuncts of `Value.LandedOrSite` (RightForget, activation, Dead-Right) at `P = Q`. -/
def Value.SiteAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (f : Value) (τ : BC.Ty)
    (Q : PathElems) : Prop :=
  (∃ (N : Value) (ρ : Lifetime) (σ τQ : BC.Ty) (ΑQ : BC.LftSet),
    Value.StructAtD D true f τ Q τQ ∧ Read f Q N ∧ BC.LftLive Γh ρ ∧
    BC.Subtype D Δ.toBC (Γh.killOpt (some ρ)) ΑQ N.toBC σ ∧
    BC.Forgettable D Δ.toBC Γh ΑQ true N.toBC ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) τQ) ∨
  (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
      (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
      (τs_l : List BC.Ty) (τQ e : BC.Ty) (ΑQ : BC.LftSet),
    Value.StructAtD D true f τ Q τQ ∧
    Read f Q (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) ∧
    BC.Subtype D Δ.toBC Γh (BC.LftSet.filterLe Γh α ΑQ) v_c.toBC e ∧
    BC.Forgettable D Δ.toBC Γh ∅ false (.mutBorrow none τ_p e) ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ (.mutLoan β (latestFuture τ_f τs_l)) τQ) ∨
  (∃ (N : Value) (τQ : BC.Ty) (α' : Option Lifetime) (τ_p' τ_c' : BC.Ty)
      (β' : Option Lifetime) (X : BC.Ty) (ΑQ : BC.LftSet),
    Value.StructAtD D true f τ Q τQ ∧ Read f Q N ∧ N.HoldsLiveRes ∧
    BC.LftDead Γh α' ∧ BC.Compat D τ_p' τ_c' ∧ BC.Compat D τ_c' X ∧
    BC.Ty.WellFormed D Δ.toBC τ_p' ∧ BC.Ty.WellFormed D Δ.toBC τ_c' ∧
    BC.Subtype D Δ.toBC Γh ΑQ N.toBC (.mutLoan (BC.LftVar.ofOpt β') X) ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ
      (.resLoan (BC.LftVar.ofOpt α') τ_p' τ_c' (BC.LftVar.ofOpt β') X) τQ) ∨
  (∃ (N : Value) (τQ σ : BC.Ty) (ΑQ : BC.LftSet),
    Value.StructAtD D true f τ Q τQ ∧ Read f Q N ∧ Value.DeadBorrowTy Γh σ ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ σ τQ)

/-- Proof-only (round m2): the **RightForget** disjunct of `Value.SiteAt`. -/
def Value.SiteRF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (f : Value) (τ : BC.Ty)
    (Q : PathElems) : Prop :=
  ∃ (N : Value) (ρ : Lifetime) (σ τQ : BC.Ty) (ΑQ : BC.LftSet),
    Value.StructAtD D true f τ Q τQ ∧ Read f Q N ∧ BC.LftLive Γh ρ ∧
    BC.Subtype D Δ.toBC (Γh.killOpt (some ρ)) ΑQ N.toBC σ ∧
    BC.Forgettable D Δ.toBC Γh ΑQ true N.toBC ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) τQ

/-- Proof-only (round m2): the **activation** disjunct of `Value.SiteAt`. -/
def Value.SiteAct (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (f : Value) (τ : BC.Ty)
    (Q : PathElems) : Prop :=
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
      (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
      (τs_l : List BC.Ty) (τQ e : BC.Ty) (ΑQ : BC.LftSet),
    Value.StructAtD D true f τ Q τQ ∧
    Read f Q (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) ∧
    BC.Subtype D Δ.toBC Γh (BC.LftSet.filterLe Γh α ΑQ) v_c.toBC e ∧
    BC.Forgettable D Δ.toBC Γh ∅ false (.mutBorrow none τ_p e) ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ (.mutLoan β (latestFuture τ_f τs_l)) τQ

/-- Proof-only (round m2): the **Dead-Right** disjunct of `Value.SiteAt`. -/
def Value.SiteDR (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (f : Value) (τ : BC.Ty)
    (Q : PathElems) : Prop :=
  ∃ (N : Value) (τQ : BC.Ty) (α' : Option Lifetime) (τ_p' τ_c' : BC.Ty)
      (β' : Option Lifetime) (X : BC.Ty) (ΑQ : BC.LftSet),
    Value.StructAtD D true f τ Q τQ ∧ Read f Q N ∧ N.HoldsLiveRes ∧
    BC.LftDead Γh α' ∧ BC.Compat D τ_p' τ_c' ∧ BC.Compat D τ_c' X ∧
    BC.Ty.WellFormed D Δ.toBC τ_p' ∧ BC.Ty.WellFormed D Δ.toBC τ_c' ∧
    BC.Subtype D Δ.toBC Γh ΑQ N.toBC (.mutLoan (BC.LftVar.ofOpt β') X) ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ
      (.resLoan (BC.LftVar.ofOpt α') τ_p' τ_c' (BC.LftVar.ofOpt β') X) τQ

/-- Proof-only (integration of base263): the **dead-borrow-type** disjunct of `Value.SiteAt`
    (the fifth case of `Value.LandedOrSite`, `Value.DeadBorrowTy`). -/
def Value.SiteDB (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (f : Value) (τ : BC.Ty)
    (Q : PathElems) : Prop :=
  ∃ (N : Value) (τQ σ : BC.Ty) (ΑQ : BC.LftSet),
    Value.StructAtD D true f τ Q τQ ∧ Read f Q N ∧ Value.DeadBorrowTy Γh σ ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ σ τQ

/-- `Value.SiteAt` is the disjunction of its four site classes. -/
theorem Value.SiteAt.cases_m2w3 {Γh : BC.LftCtx} {f : Value} {τ : BC.Ty} {Q : PathElems}
    (h : Value.SiteAt D Δ Γh f τ Q) :
    Value.SiteRF D Δ Γh f τ Q ∨ Value.SiteAct D Δ Γh f τ Q ∨ Value.SiteDR D Δ Γh f τ Q ∨
      Value.SiteDB D Δ Γh f τ Q := h

/-- **ABS′'s conclusion split**: landed by the anchor, or a prefix of `P` is a realization site. -/
theorem Value.LandedOrSite.cases {Γh : BC.LftCtx} {f : Value} {τ : BC.Ty} {P : PathElems}
    (h : Value.LandedOrSite D Δ Γh f τ P) :
    (∃ (S₁ S₂ : PathElems) (A : BC.Ty), P = S₁ ++ S₂ ∧
        Value.StructAtD D true f τ S₁ (.bot A)) ∨
      ∃ Q R, P = Q ++ R ∧ Value.SiteAt D Δ Γh f τ Q := by
  rcases h with h | ⟨Q, R, N, ρ, σ, τQ, ΑQ, hP, h₁, h₂, h₃, h₄, h₅, h₆⟩ |
    ⟨Q, R, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e, ΑQ, hP, h₁, h₂, h₃, h₄, h₅⟩ |
    ⟨Q, R, N, τQ, α', τ_p', τ_c', β', X, ΑQ, hP, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ |
    ⟨Q, R, N, τQ, σ, ΑQ, hP, h₁, h₂, h₃, h₄⟩
  · exact .inl h
  · exact .inr ⟨Q, R, hP, .inl ⟨N, ρ, σ, τQ, ΑQ, h₁, h₂, h₃, h₄, h₅, h₆⟩⟩
  · exact .inr ⟨Q, R, hP, .inr (.inl ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e, ΑQ, h₁,
      h₂, h₃, h₄, h₅⟩)⟩
  · exact .inr ⟨Q, R, hP, .inr (.inr (.inl ⟨N, τQ, α', τ_p', τ_c', β', X, ΑQ, h₁, h₂, h₃, h₄, h₅,
      h₆, h₇, h₈, h₉, h₁₀⟩))⟩
  · exact .inr ⟨Q, R, hP, .inr (.inr (.inr ⟨N, τQ, σ, ΑQ, h₁, h₂, h₃, h₄⟩))⟩

/-- Proof-only (K″ D8): **a pending realization site at `Q` of `root`**: a realization site
    (`Value.SiteAt`) of the value of a type anchor of `root` above `Q`, read at the anchor's
    typing. -/
def Value.PendingSite (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (Q : PathElems) : Prop :=
  ∃ (Q₀ Q₁ : PathElems) (v : Value) (τ : BC.Ty), Q = Q₀ ++ Q₁ ∧
    root.TypeAnchor D Q₀ v τ ∧ Value.SiteAt D Δ Γh v τ Q₁

/-- Proof-only (round m5, Route A′ of `reports/bc3-inv-siteinside-m4.md`): **a pending
    RightForget or activation site at `Q`** (the site classes a walk step realizes:
    `Value.SiteRF` by a VML leaf, `Value.SiteAct` by a de-reservation or an ARL wrap). -/
def Value.PendingSiteRA (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (Q : PathElems) : Prop :=
  ∃ (Q₀ Q₁ : PathElems) (v : Value) (τ : BC.Ty), Q = Q₀ ++ Q₁ ∧
    root.TypeAnchor D Q₀ v τ ∧ (Value.SiteRF D Δ Γh v τ Q₁ ∨ Value.SiteAct D Δ Γh v τ Q₁)

/-- Proof-only (K″ D8): **the path `P` of `root` lies at or below a pending site** (round m6:
    widened from "strictly below" — ABS′'s site may be at the subject's own node). -/
def Value.BelowPendingSite (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (P : PathElems) : Prop :=
  ∃ Q R, P = Q ++ R ∧ Value.PendingSite D Δ Γh root Q

/-- Proof-only (round m8, w3): **the path `P` of `root` lies at or below a pending RightForget or
    activation site** (the sites the walk realizes; `Env.NoPendingSubject` is restricted to
    them). -/
def Value.BelowPendingSiteRA (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (P : PathElems) : Prop :=
  ∃ Q R, P = Q ++ R ∧ Value.PendingSiteRA D Δ Γh root Q

theorem Value.BelowPendingSiteRA.toBPS_m8w3 {Γh : BC.LftCtx} {root : Value} {P : PathElems}
    (h : Value.BelowPendingSiteRA D Δ Γh root P) : Value.BelowPendingSite D Δ Γh root P := by
  obtain ⟨Q, R, rfl, Q₀, Q₁, v, τ, rfl, hanc, hs⟩ := h
  exact ⟨Q₀ ++ Q₁, R, rfl, Q₀, Q₁, v, τ, rfl, hanc, hs.elim .inl fun h => .inr (.inl h)⟩

/-- Proof-only (K″ D8): `Env.TrackedCrossPromise` with its conclusion relaxed to "promise-landed,
    or below a pending site" (the subject's position in `root`, `π.projs ++ .deref :: X`). -/
def Env.TrackedCrossPromiseNext (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx)
    (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ b, α = some b ∧ b ∈ L k ∧ b ∉ Φ k) →
    root.ExposedMB D π.projs → w.LandSubjectAt X a → a ∉ Φ k →
    Value.PromiseLanded D Ω root π.projs w τ_p X a ∨
      Value.BelowPendingSite D Δ Γh root (π.projs ++ .deref :: X)

/-- Proof-only (K″ D8): `Env.OuterLoansLandedD` with its conclusion relaxed to "landed, or below a
    pending site". -/
def Env.OuterLoansLandedDNext (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx)
    (Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (α₀ : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    root.LandSubjectAt π.projs α₀ → α₀ ∉ Φ k →
    root.LandedAt D Ω π.projs α₀ ∨ Value.BelowPendingSite D Δ Γh root π.projs

/-- Proof-only (K″ D8): **P3D along the walk**, `Env.P3DK` relaxed by pending sites. -/
def Env.P3DNext (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (L Φ : Nat → Finset Lifetime)
    (Ω : Env) : Prop :=
  Env.TrackedCrossPromiseNext D Δ Γh L Φ Ω ∧ Env.OuterLoansLandedDNext D Δ Γh Φ Ω

/-- Proof-only (K″ D8, repair C9 of `reports/bc3-atk-k11c.md`): **no subject of `Env.P3DNext`
    is still owed by a pending RightForget or activation site**: every subject at or below such a
    site has the full conclusion. Quantified over subjects, not sites (a global "no pending site"
    is FALSE). Round m8 (w3, approved): restricted to the sites the walk realizes
    (`Value.BelowPendingSiteRA`); the subjects owed only by Dead-Right or dead-borrow-type sites
    are `Env.DeadSitesLanded`, owed at the walk's end by `Env.ProgressOpen.deadSiteLanded`. -/
def Env.NoPendingSubject (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx)
    (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  (∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ b, α = some b ∧ b ∈ L k ∧ b ∉ Φ k) →
    root.ExposedMB D π.projs → w.LandSubjectAt X a → a ∉ Φ k →
    Value.BelowPendingSiteRA D Δ Γh root (π.projs ++ .deref :: X) →
    Value.PromiseLanded D Ω root π.projs w τ_p X a) ∧
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (α₀ : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    root.LandSubjectAt π.projs α₀ → α₀ ∉ Φ k →
    Value.BelowPendingSiteRA D Δ Γh root π.projs → root.LandedAt D Ω π.projs α₀

/-- Proof-only (round m8, w3): **the subjects owed only by Dead-Right or dead-borrow-type sites
    are landed**: a subject at or below a pending site but at or below no pending RightForget or
    activation site has the full conclusion (no walk step realizes those sites). -/
def Env.DeadSitesLanded (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx)
    (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  (∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ b, α = some b ∧ b ∈ L k ∧ b ∉ Φ k) →
    root.ExposedMB D π.projs → w.LandSubjectAt X a → a ∉ Φ k →
    Value.BelowPendingSite D Δ Γh root (π.projs ++ .deref :: X) →
    ¬ Value.BelowPendingSiteRA D Δ Γh root (π.projs ++ .deref :: X) →
    Value.PromiseLanded D Ω root π.projs w τ_p X a) ∧
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (α₀ : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    root.LandSubjectAt π.projs α₀ → α₀ ∉ Φ k →
    Value.BelowPendingSite D Δ Γh root π.projs →
    ¬ Value.BelowPendingSiteRA D Δ Γh root π.projs → root.LandedAt D Ω π.projs α₀

/-- **P3D in the K11 form is P3D along the walk** (the walk's start). -/
theorem Env.P3DK.toNext {Γh : BC.LftCtx} {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.P3DK D L Φ Ω) : Env.P3DNext D Δ Γh L Φ Ω :=
  ⟨fun k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr ht he hl ha =>
      .inl (h.1 k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr ht he hl ha),
    fun k π x root α₀ ho hb hl ha => .inl (h.2 k π x root α₀ ho hb hl ha)⟩

/-- **Full P3D at the walk's end** (K″-10 with C9's repair; round m8): with no subject still owed
    by a pending RightForget or activation site (`hno`) and the subjects owed only by Dead-Right
    or dead-borrow-type sites landed (`hdr`), every relaxed conclusion is the full one. -/
theorem Env.P3DNext.done_m8w3 {Γh : BC.LftCtx} {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.P3DNext D Δ Γh L Φ Ω) (hno : Env.NoPendingSubject D Δ Γh L Φ Ω)
    (hdr : Env.DeadSitesLanded D Δ Γh L Φ Ω) : Env.P3DK D L Φ Ω := by
  classical
  refine ⟨fun k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr ht he hl ha => ?_,
    fun k π x root α₀ ho hb hl ha => ?_⟩
  · refine (h.1 k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr ht he hl ha).elim id fun hs => ?_
    by_cases hra : Value.BelowPendingSiteRA D Δ Γh root (π.projs ++ .deref :: X)
    · exact hno.1 k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr ht he hl ha hra
    · exact hdr.1 k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr ht he hl ha hs hra
  · refine (h.2 k π x root α₀ ho hb hl ha).elim id fun hs => ?_
    by_cases hra : Value.BelowPendingSiteRA D Δ Γh root π.projs
    · exact hno.2 k π x root α₀ ho hb hl ha hra
    · exact hdr.2 k π x root α₀ ho hb hl ha hs hra

/-- The landing half of `Env.P3DNext` from the full landing half. -/
theorem Env.OuterLoansLandedD.toNext {Γh : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.OuterLoansLandedD D Φ Ω) : Env.OuterLoansLandedDNext D Δ Γh Φ Ω :=
  fun k π x root α₀ ho hb hl ha => .inl (h k π x root α₀ ho hb hl ha)

/-- **P3D along the walk depends only on the frames below the current one** and on the anchor
    chains of the whole environment (`hC`): every current-frame step keeping the chains keeps it
    (the twin of `Env.P3D.of_outFrames_eq`; a pending site is read in the binding's value only). -/
theorem Env.P3DNext.of_outFrames_eq {Γh : BC.LftCtx} {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.P3DNext D Δ Γh L Φ Ω) (hout : Ω'.outFrames = Ω.outFrames)
    (hC : Env.ChainSubTuD Ω Ω') : Env.P3DNext D Δ Γh L Φ Ω' := by
  refine ⟨fun k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr ht he hl ha => ?_,
    fun k π x root α₀ ho hb hl ha => ?_⟩
  · obtain ⟨π₀, hp, ho₀, hb₀⟩ := Env.iterate_outFrames_of_eq_tuD hout ho hb
    rw [← hp] at hr he ⊢
    exact (h.1 k π₀ x root ℓ α₀ α τ_p_0 τ_p w X a ho₀ hb₀ hr ht he hl ha).imp_left
      fun hp => hp.of_chain (hC a)
  · obtain ⟨π₀, hp, ho₀, hb₀⟩ := Env.iterate_outFrames_of_eq_tuD hout ho hb
    rw [← hp] at hl ⊢
    exact (h.2 k π₀ x root α₀ ho₀ hb₀ hl ha).imp_left fun hp => hp.of_chain_kst (hC α₀)

/-! ### The landing half of `Env.P3DNext` across a write at a binding (round m1)

A write at `W` of a binding keeps a subject not below `W` and its landing
(`Value.LandSubjectAt.write_tuD`, `Value.LandedAt.write_tuD`); it keeps a pending site above the
subject unless it writes strictly inside the site's node (`Value.WriteInPendingSite`): the anchor
is kept (`Value.TypeAnchor.write_tuD`), and so is a site whose node the write does not reach
(`Value.SiteAt.write_off_m1w3`). -/

/-- Proof-only (round m1): **the write at `W` lies strictly inside the node of a pending site
    above the path `P`** of `root` (the one case where a write not above `P` may change the
    site). -/
def Value.WriteInPendingSite (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (P W : PathElems) : Prop :=
  ∃ Q R Z, P = Q ++ R ∧ W = Q ++ Z ∧ Z ≠ [] ∧ Value.PendingSite D Δ Γh root Q

/-- **A realization site is kept by a write off its path**: the walk to the site and the site's
    node are read along `Q`, which the write at `Z` neither passes nor reaches. -/
theorem Value.SiteAt.write_off_m1w3 {Γh : BC.LftCtx} {v v' x : Value} {τ : BC.Ty}
    {Q Z : PathElems} (h : Value.SiteAt D Δ Γh v τ Q) (hw : Write v Z x v') (hZQ : ¬ Z <+: Q)
    (hQZ : ¬ Q <+: Z) (hxH : x.HoldsLiveRes → ∀ n, Read v Z n → n.HoldsLiveRes) :
    Value.SiteAt D Δ Γh v' τ Q := by
  have hst : ∀ {τQ : BC.Ty}, Value.StructAtD D true v τ Q τQ →
      Value.StructAtD D true v' τ Q τQ := fun hs =>
    hs.write_tuD hw (fun e Y he => hZQ ⟨e :: Y, he.symm⟩)
      (fun he => absurd (he ▸ List.prefix_refl Z) hZQ) fun _ => hxH
  have hrd : ∀ {N : Value}, Read v Q N → Read v' Q N := fun hr => by
    obtain ⟨N', hr', hN⟩ := Write.read_not_below_tuD hw hr hZQ
    rcases hN with rfl | ⟨Z', hZ', -, -⟩
    · exact hr'
    · exact absurd ⟨Z', hZ'.symm⟩ hQZ
  rcases h with ⟨N, ρ, σ, τQ, ΑQ, h₁, h₂, h₃, h₄, h₅, h₆⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e, ΑQ, h₁, h₂, h₃, h₄, h₅⟩ |
    ⟨N, τQ, α', τ_p', τ_c', β', X, ΑQ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ |
    ⟨N, τQ, σ, ΑQ, h₁, h₂, h₃, h₄⟩
  · exact .inl ⟨N, ρ, σ, τQ, ΑQ, hst h₁, hrd h₂, h₃, h₄, h₅, h₆⟩
  · exact .inr (.inl ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e, ΑQ, hst h₁, hrd h₂, h₃,
      h₄, h₅⟩)
  · exact .inr (.inr (.inl ⟨N, τQ, α', τ_p', τ_c', β', X, ΑQ, hst h₁, hrd h₂, h₃, h₄, h₅, h₆, h₇,
      h₈, h₉, h₁₀⟩))
  · exact .inr (.inr (.inr ⟨N, τQ, σ, ΑQ, hst h₁, hrd h₂, h₃, h₄⟩))

/-- **A pending site above a subject is kept by a write not above the subject**, unless the write
    lies strictly inside the site's node. -/
theorem Value.BelowPendingSite.write_m1w3 {Γh : BC.LftCtx} {root root' x : Value}
    {W P : PathElems} (h : Value.BelowPendingSite D Δ Γh root P) (hw : Write root W x root')
    (hWP : ¬ W <+: P) (hxH : x.HoldsLiveRes → ∀ n, Read root W n → n.HoldsLiveRes) :
    Value.BelowPendingSite D Δ Γh root' P ∨ Value.WriteInPendingSite D Δ Γh root P W := by
  obtain ⟨Q, R, rfl, Q₀, Q₁, v, τ, rfl, hanc, hsite⟩ := h
  by_cases hQW : Q₀ ++ Q₁ <+: W
  · obtain ⟨Z, rfl⟩ := hQW
    refine .inr ⟨Q₀ ++ Q₁, R, Z, rfl, rfl, ?_, Q₀, Q₁, v, τ, rfl, hanc, hsite⟩
    rintro rfl
    exact hWP (by simp)
  · have hWQ : ¬ W <+: Q₀ ++ Q₁ := fun h' => hWP (h'.trans (List.prefix_append _ _))
    have hWQ₀ : ¬ W <+: Q₀ := fun h' => hWQ (h'.trans (List.prefix_append _ _))
    have hrQ₀ : Read root Q₀ v := by
      obtain ⟨_, -, hr, -⟩ := hanc
      exact hr
    obtain ⟨v', hanc', hv'⟩ := hanc.write_tuD hw hWQ₀ hxH
    refine .inl ⟨Q₀ ++ Q₁, R, rfl, Q₀, Q₁, v', τ, rfl, hanc', ?_⟩
    rcases hv' with rfl | ⟨Z, rfl, -, hwZ⟩
    · exact hsite
    · exact hsite.write_off_m1w3 hwZ (fun h' => hWQ ((List.prefix_append_right_inj Q₀).mpr h'))
        (fun h' => hQW ((List.prefix_append_right_inj Q₀).mpr h'))
        fun hx n hn => hxH hx n (hrQ₀.append hn)

/-! ### Writes at a subject's own position (round m1: the de-reservation's own subject)

A write at `P` replacing `n` by a node `x` of the same head (`Value.HeadKeptTuD true n x`, e.g.
`RL(true)` by `RL(false)`) holding no live reservation keeps every landing of `P`: each disjunct
reads strictly above `P`, or ends at `P` through a walk that only reads the head of the node. -/

/-- **A typing anchor is kept by a write at its own position** (the endpoint twin of
    `Value.TypeAnchor.write_tuD`): the anchor reads its fold, borrow or loan strictly above. -/
theorem Value.TypeAnchor.write_at_m1w3 {root root' x v : Value} {Q : PathElems} {τ : BC.Ty}
    (h : root.TypeAnchor D Q v τ) (hw : Write root Q x root') (hxH : ¬ x.HoldsLiveRes) :
    root'.TypeAnchor D Q x τ := by
  obtain ⟨Q₀, hsp, -, hcase⟩ := h
  have hW₀ : ¬ Q <+: Q₀ := by
    rcases hcase with ⟨k, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ |
        ⟨-, -, -, -, -, -, rfl, -⟩
    · exact fun h' => by
        have hl := h'.length_le
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        omega
    · exact fun h' => by
        have hl := h'.length_le
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        omega
    · exact fun h' => by
        have hl := h'.length_le
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        omega
  have hsp' : root'.FoldedSpineAlong Q₀ :=
    Value.FoldedSpineAlong.write_tuD hsp hw fun e Y he => hW₀ ⟨e :: Y, he.symm⟩
  refine ⟨Q₀, hsp', hw.readback, ?_⟩
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, hτe⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, hτe⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrK hW₀
    obtain ⟨vs', rfl⟩ : ∃ vs', n' = .adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨vs, rfl⟩
      · exact Write.adt_fwd_tuD hwZ hZ
    exact .inl ⟨k, T, n, αs, θ₀, τs, vs', ηs, ζ, φ, T_d, rfl, hrn', hT, hτ⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrB hW₀
    obtain ⟨c', rfl⟩ : ∃ c', n' = .activatedResBorrow α τ_p β τ_f c' := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨c, rfl⟩
      · exact Write.arb_fwd_tuD hwZ hZ
    exact .inr (.inl ⟨α, τ_p, β, τ_f, c', rfl, hrn', hτe⟩)
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrL hW₀
    obtain ⟨c₁, rfl, hc₁, hres₁⟩ : ∃ c₁, n' = .activatedResLoan α τ_p τ_c β τ_f c₁ ∧
        c₁.FoldedSpineAlong [.loan] ∧ ¬ c₁.HoldsLiveRes := by
      rcases hn' with rfl | ⟨Z, hWZ, hZ, hwZ⟩
      · exact ⟨c, rfl, hcs, hres⟩
      · cases Z with
        | nil => exact absurd rfl hZ
        | cons e Z =>
            obtain ⟨c₀, c', hc, hwc, rfl⟩ := Write.cons_tuD hwZ
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                refine ⟨c', rfl, ?_⟩
                cases Z with
                | nil => simp at hWZ
                | cons e₁ Z =>
                    exact ⟨(Write.foldedSpineAlong_single hwc .loan).mpr hcs,
                      fun h => hres (Write.holdsLiveRes_back hwc (fun hx => absurd hx hxH) h)⟩
            | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc
    exact .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c₁, rfl, hrn', hc₁, hres₁, hτe⟩)

/-- **Deep below ⊥ is kept by a write at the path** of a node of the same head (the endpoint
    twin of `Value.BelowBotD.write_tuD`). -/
theorem Value.BelowBotD.write_at_m1w3 {root root' x n : Value} {S : PathElems}
    (h : root.BelowBotD D S) (hw : Write root S x root') (hr : Read root S n)
    (hK : Value.HeadKeptTuD true n x) (hxH : ¬ x.HoldsLiveRes) : root'.BelowBotD D S := by
  obtain ⟨Q, v, τ, S₁, S₂, A, hS, hanc, hst⟩ := h
  have hrQ : Read root Q v := by
    obtain ⟨_, -, hrQ, -⟩ := hanc
    exact hrQ
  by_cases hSQ : S <+: Q
  · obtain ⟨rfl, rfl⟩ : S₁ = [] ∧ S₂ = [] := by
      have hl := hSQ.length_le
      rw [hS] at hl
      simp only [List.length_append] at hl
      exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    simp only [List.append_nil] at hS
    subst hS
    obtain rfl := Read.det hrQ hr
    refine ⟨S, x, τ, [], [], A, by simp, hanc.write_at_m1w3 hw hxH, ?_⟩
    refine hst.write_tuD (.base rfl rfl) (fun e Y he => by simp at he) (fun _ m hm => ?_)
      fun _ hx => absurd hx hxH
    obtain rfl := Read.det hm (.base rfl rfl)
    exact hK
  · obtain ⟨v', hanc', hv'⟩ := hanc.write_tuD hw hSQ fun hx => absurd hx hxH
    refine ⟨Q, v', τ, S₁, S₂, A, hS, hanc', ?_⟩
    rcases hv' with rfl | ⟨Z, hZ, -, hwZ⟩
    · exact hst
    · have hZ' : Z = S₁ ++ S₂ := by
        have h' := hZ.symm.trans hS
        rw [List.append_assoc] at h'
        exact List.append_cancel_left h'
      subst hZ'
      refine hst.write_tuD hwZ (fun e Y he => ?_) (fun _ m hm => ?_) fun _ hx => absurd hx hxH
      · have hl := congrArg List.length he
        simp only [List.length_append, List.length_cons] at hl
        omega
      · have hm' : Read root S m := by
          rw [hS, List.append_assoc]
          exact hrQ.append hm
        obtain rfl := Read.det hm' hr
        exact hK

/-- **Activated content is kept by a write at the path** (it reads its activated node strictly
    above). -/
theorem Value.InArlArbContent.write_at_m1w3 {root root' x : Value} {P : PathElems}
    (h : root.InArlArbContent P) (hw : Write root P x root') : root'.InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  have hW₀ : ¬ Q₀ ++ .loan :: R <+: Q₀ := fun h' => by
    have hl := h'.length_le
    simp only [List.length_append, List.length_cons] at hl
    omega
  obtain ⟨u', hru', hu'⟩ := Write.read_not_below_tuD hw hru hW₀
  refine ⟨Q₀, R, u', rfl, hru', ?_⟩
  rcases hu' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact hu
  · rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
    · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hwZ hZ
      exact .inl ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hwZ hZ
      exact .inr ⟨_, _, _, _, _, _, rfl⟩

/-- **The hiding-chain fold of a path is kept by a write at the path** (the fold is strictly
    above). -/
theorem Value.InsideFoldedHidingChainAlong.write_at_m1w3 {E : Env} {root root' x : Value}
    {P : PathElems} {α₀ : Lifetime} (h : root.InsideFoldedHidingChainAlong E P α₀)
    (hw : Write root P x root') : root'.InsideFoldedHidingChainAlong E P α₀ := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, hη⟩ := h
  have hW₀ : ¬ Q ++ e :: S <+: Q := fun h' => by
    have hl := h'.length_le
    simp only [List.length_append, List.length_cons] at hl
    omega
  obtain ⟨u', hru', hu'⟩ := Write.read_not_below_tuD hw hr hW₀
  rcases hu' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hru', hη⟩
  · obtain ⟨υs', rfl⟩ := Write.adt_fwd_tuD hwZ hZ
    exact ⟨Q, e, S, T, n, αs, τs, υs', ηs, ζ, φ, rfl, hru', hη⟩

/-- **Landing is kept by a write at the path** of a node of the same head holding no live
    reservation. -/
theorem Value.LandedAt.write_at_m1w3 {E : Env} {root root' x n : Value} {P : PathElems}
    {α₀ : Lifetime} (h : root.LandedAt D E P α₀) (hw : Write root P x root') (hr : Read root P n)
    (hK : Value.HeadKeptTuD true n x) (hxH : ¬ x.HoldsLiveRes) : root'.LandedAt D E P α₀ := by
  rcases h with hns | hbb | harl | hfc
  · refine .inl fun hs' => hns (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hr)
      fun e Y he => ?_)
    have hl := congrArg List.length he
    simp only [List.length_append, List.length_cons] at hl
    omega
  · exact .inr (.inl (hbb.write_at_m1w3 hw hr hK hxH))
  · exact .inr (.inr (.inl (harl.write_at_m1w3 hw)))
  · exact .inr (.inr (.inr (hfc.write_at_m1w3 hw)))

/-- **The promise landing is kept by a write at the subject** of a node of the same head
    holding no live reservation (the content rewritten at `X`, the binding at the subject's
    position). -/
theorem Value.PromiseLanded.write_at_m1w3 {E : Env} {root root' x n : Value} {S : PathElems}
    {w w' : Value} {τ_p : BC.Ty} {X : PathElems} {a : Lifetime}
    (h : Value.PromiseLanded D E root S w τ_p X a) (hw : Write root (S ++ .deref :: X) x root')
    (hwX : Write w X x w') (hrX : Read w X n) (hK : Value.HeadKeptTuD true n x)
    (hxH : ¬ x.HoldsLiveRes) : Value.PromiseLanded D E root' S w' τ_p X a := by
  rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hfc
  · refine .inl ⟨S₁, S₂, B, rfl, hst.write_tuD hwX (fun e Z he => ?_) (fun _ m hm => ?_)
      fun _ hx => absurd hx hxH⟩
    · have hl := congrArg List.length he
      simp only [List.length_append, List.length_cons] at hl
      omega
    · obtain rfl := Read.det hm hrX
      exact hK
  · refine .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD hs
      (Write.reverse_tuD hwX hrX) fun e Z he => ?_))
    have hl := congrArg List.length he
    simp only [List.length_append, List.length_cons] at hl
    omega
  · exact .inr (.inr (.inl (hbb.write_at_m1w3 hwX hrX hK hxH)))
  · exact .inr (.inr (.inr (.inl (harl.write_at_m1w3 hwX))))
  · exact .inr (.inr (.inr (.inr (hfc.write_at_m1w3 hw))))

/-- **A path at or below a pending site is inside the site's node for a write at the path**, or
    (round m6) the site is at the path itself. -/
theorem Value.BelowPendingSite.writeIn_self_m1w3 {Γh : BC.LftCtx} {root : Value}
    {P : PathElems} (h : Value.BelowPendingSite D Δ Γh root P) :
    Value.WriteInPendingSite D Δ Γh root P P ∨ Value.PendingSite D Δ Γh root P := by
  obtain ⟨Q, R, rfl, hs⟩ := h
  cases R with
  | nil => exact .inr (by simpa using hs)
  | cons e R => exact .inl ⟨Q, e :: R, e :: R, rfl, rfl, by simp, hs⟩

/-- **A subject after a write at `W`, read back** (the Next form of
    `Value.LandSubjectAt.write_back_deadEnd_tuD`): landed (at or below `W`, `hbelow`), or the
    source's subject at the same path (not below `W`; or at `W` itself, `hbelow`'s second case),
    whose landing carries over and whose pending site is kept or contains the write. -/
theorem Value.LandSubjectAt.next_back_m1w3 {Γh : BC.LftCtx} {E : Env} {root root' x u : Value}
    {W P : PathElems} {α₀ : Lifetime} {R : Prop} (hw : Write root W x root') (hr : Read root W u)
    (hxH : x.HoldsLiveRes → ∀ n, Read root W n → n.HoldsLiveRes)
    (hbelow : W <+: P → root'.LandedAt D E P α₀ ∨
      (P = W ∧ root.LandSubjectAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀) ∧
        R))
    (h : root'.LandSubjectAt P α₀) :
    root'.LandedAt D E P α₀ ∨
      (root.LandSubjectAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀) ∧
        (Value.BelowPendingSite D Δ Γh root P →
          Value.BelowPendingSite D Δ Γh root' P ∨ Value.WriteInPendingSite D Δ Γh root P W ∨
            (P = W ∧ Value.PendingSite D Δ Γh root P ∧ R))) := by
  by_cases hWP : W <+: P
  · rcases hbelow hWP with hL | ⟨rfl, hl₀, hlift, hR⟩
    · exact .inl hL
    · exact .inr ⟨hl₀, hlift,
        fun hp => .inr (hp.writeIn_self_m1w3.imp_right fun h => ⟨rfl, h, hR⟩)⟩
  · exact .inr ⟨Value.LandSubjectAt.write_tuD h (Write.reverse_tuD hw hr) hWP,
      fun hl => hl.write_tuD hw hr hWP, fun hp => (hp.write_m1w3 hw hWP hxH).imp_right .inl⟩

/-- **The landing half of `Env.P3DNext` across an update of a binding** (the Next form of
    `Env.P3D.update_tuD`'s landing half): each subject of the new value is landed, or is the old
    value's at the same path, its landing and its pending site (or a landing) carrying over. -/
theorem Env.OuterLoansLandedDNext.update_m1w3 {Γh : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : Binder} {root out : Value}
    (h : Env.OuterLoansLandedDNext D Δ Γh Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hLL : ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), out.LandSubjectAt P α₀ → α₀ ∉ Φ k →
      out.LandedAt D Ω P α₀ ∨
        (root.LandSubjectAt P α₀ ∧ (root.LandedAt D Ω P α₀ → out.LandedAt D Ω P α₀) ∧
          (Value.BelowPendingSite D Δ Γh root P →
            out.LandedAt D Ω P α₀ ∨ Value.BelowPendingSite D Δ Γh out P)))
    (hC : Env.ChainSubTuD Ω (Ω.update i out)) :
    Env.OuterLoansLandedDNext D Δ Γh Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro d π x root' α₀ ho hb hl' hΦ
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  have ho₀ : (Env.outFrames^[d] Ω).OutsideCurFrame π :=
    Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj
  have hb₀ : ∀ v, Ω.bindings[π.pos + Call.Env.outOffset d Ω]? = some (.named x, v) →
      (Env.outFrames^[d] Ω).bindings[π.pos]? = some (.named x, v) := fun v hv => by
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hv
  by_cases hji : π.pos + Call.Env.outOffset d Ω = i
  · rw [hji, List.getElem?_set_self hlt] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases hLL d π.projs α₀ hl' hΦ with hL | ⟨hl₀, hlift, hpend⟩
    · exact .inl (hL.of_chain_kst (hC α₀))
    · rcases h d π x root α₀ ho₀ (hb₀ root (hji ▸ hget)) hl₀ hΦ with hL | hP
      · exact .inl ((hlift hL).of_chain_kst (hC α₀))
      · exact (hpend hP).imp_left fun hL => hL.of_chain_kst (hC α₀)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h d π x root' α₀ ho₀ (hb₀ root' hb) hl' hΦ).imp_left fun hL =>
      hL.of_chain_kst (hC α₀)

/-! ### The promise half of `Env.P3DNext` across a write at a binding (round m1) -/

/-- A write through the content of a mutable borrow rewrites its content (w3's copy of
    `Write.through_mutBorrow`, `Reorg/EndLifetimes/WrapV.lean`, not imported here). -/
theorem Write.through_mutBorrow_m1w3 {v v' x w : Value} {A S : PathElems} {ℓ : LoanId}
    {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty}
    (hw : Write v (A ++ .deref :: S) x v') (hr : Read v A (.mutBorrow ℓ β₀ β σ_0 σ w)) :
    ∃ w', Write w S x w' ∧ Read v' A (.mutBorrow ℓ β₀ β σ_0 σ w') := by
  obtain ⟨m, m', hm, hmw, hout⟩ := Write.split hw
  obtain rfl := Read.det hm hr
  cases hmw with
  | derefMutBorrow hv hp hout' hw' =>
      cases hv
      cases hout'
      simp only [List.cons.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      exact ⟨_, hw', hout.readback⟩
  | base hp _ => cases hp
  | bot hv | var hv | derefBox hv | pinnedMutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | deadShrBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | activatedResBorrow hv | resLoan hv
  | activatedResLoan hv | cyclicResLoan hv | ifThenElse hv | fieldTuple hv | fieldAdt hv =>
      simp_all

/-- **An exposed borrow after a write not above it was exposed before.** -/
theorem Value.ExposedMB.write_back_m1w3 {root root' x u : Value} {W S : PathElems}
    (h : root'.ExposedMB D S) (hw : Write root W x root') (hr : Read root W u)
    (hWS : ¬ W <+: S) : root.ExposedMB D S := by
  obtain ⟨hs, hb, ha⟩ := h
  exact ⟨Value.FoldedSpineAlong.write_tuD hs (Write.reverse_tuD hw hr)
      fun e Y he => hWS ⟨e :: Y, he.symm⟩,
    fun hb₀ => hb (hb₀.write_res_tuD hw hr hWS), fun ha₀ => ha (ha₀.write_tuD hw hWS)⟩

/-- **The promise landing across a write**: the borrow's content `w` rewritten at `Y` off the
    subject's path (or kept, `hww`), and the binding written off the subject's position (the
    hiding-chain disjunct). -/
theorem Value.PromiseLanded.write_m1w3 {E : Env} {root root' x : Value} {W S : PathElems}
    {w w' : Value} {τ_p : BC.Ty} {X : PathElems} {a : Lifetime}
    (h : Value.PromiseLanded D E root S w τ_p X a) (hw : Write root W x root')
    (hWF : ¬ W <+: S ++ .deref :: X) (hxH : ¬ x.HoldsLiveRes)
    (hww : w' = w ∨ ∃ Y u, Write w Y x w' ∧ Read w Y u ∧ ¬ Y <+: X) :
    Value.PromiseLanded D E root' S w' τ_p X a := by
  rcases h with hc | hns | hbb | harl | hfc
  · rcases hww with rfl | ⟨Y, u, hwY, -, hYX⟩
    · exact .inl hc
    · obtain ⟨S₁, S₂, B, rfl, hst⟩ := hc
      refine .inl ⟨S₁, S₂, B, rfl, hst.write_tuD hwY
        (fun e Z he => hYX ⟨e :: Z ++ S₂, by rw [he]; simp⟩) (fun he => ?_)
        fun _ hx => absurd hx hxH⟩
      exact absurd ⟨S₂, he ▸ rfl⟩ hYX
  · rcases hww with rfl | ⟨Y, u, hwY, hrY, hYX⟩
    · exact .inr (.inl hns)
    · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD hs
        (Write.reverse_tuD hwY hrY) fun e Z he => hYX ⟨e :: Z, he.symm⟩))
  · rcases hww with rfl | ⟨Y, u, hwY, hrY, hYX⟩
    · exact .inr (.inr (.inl hbb))
    · exact .inr (.inr (.inl (hbb.write_res_tuD hwY hrY hYX)))
  · rcases hww with rfl | ⟨Y, u, hwY, -, hYX⟩
    · exact .inr (.inr (.inr (.inl harl)))
    · exact .inr (.inr (.inr (.inl (harl.write_tuD hwY hYX))))
  · exact .inr (.inr (.inr (.inr (hfc.write_tuD hw hWF))))

/-- **A promise subject after a write at `W`, read back** (the promise twin of
    `Value.LandSubjectAt.next_back_m1w3`): promise-landed (a subject at or below the written node,
    `hat`), or the source's borrow at the same path, exposed, with the source's subject at the same
    path in its content, whose promise landing carries over and whose pending site is kept or
    contains the write (a subject at the written node itself may be read back, `hat`'s second
    case). No exposed borrow lies at or below the written node (`habove`). -/
theorem Value.promiseNext_back_m1w3 {Γh : BC.LftCtx} {E : Env} {G : Lifetime → Prop}
    {root out x u : Value} {W : PathElems} {R : Prop} (hw : Write root W x out)
    (hr : Read root W u)
    (hxH : ¬ x.HoldsLiveRes)
    (habove : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), W <+: S →
      Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ out.ExposedMB D S)
    (hat : ∀ (S Y T : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value) (a : Lifetime), W = S ++ .deref :: Y →
      Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → Write w Y x w' → Read w Y u →
      w'.LandSubjectAt (Y ++ T) a → G a →
      Value.PromiseLanded D E out S w' τ_p (Y ++ T) a ∨
        (T = [] ∧ w.LandSubjectAt Y a ∧
          (Value.PromiseLanded D E root S w τ_p Y a → Value.PromiseLanded D E out S w' τ_p Y a) ∧
          R))
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} {X : PathElems} {a : Lifetime}
    (hm : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) (he : out.ExposedMB D S)
    (hl : w'.LandSubjectAt X a) (hG : G a) :
    Value.PromiseLanded D E out S w' τ_p X a ∨
      ∃ w, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root.ExposedMB D S ∧
        w.LandSubjectAt X a ∧
        (Value.PromiseLanded D E root S w τ_p X a → Value.PromiseLanded D E out S w' τ_p X a) ∧
        (Value.BelowPendingSite D Δ Γh root (S ++ .deref :: X) →
          Value.BelowPendingSite D Δ Γh out (S ++ .deref :: X) ∨
            Value.WriteInPendingSite D Δ Γh root (S ++ .deref :: X) W ∨
              (S ++ .deref :: X = W ∧ Value.PendingSite D Δ Γh root (S ++ .deref :: X) ∧
                R)) := by
  by_cases hWS : W <+: S
  · exact absurd he (habove S ℓ α₀ α τ_p_0 τ_p w' hWS hm)
  have hrev : Write out W u root := Write.reverse_tuD hw hr
  have hxH' : x.HoldsLiveRes → ∀ n, Read root W n → n.HoldsLiveRes := fun hx => absurd hx hxH
  by_cases hSW : S <+: W
  · obtain ⟨Z, rfl⟩ := hSW
    cases Z with
    | nil => exact absurd (by simp) hWS
    | cons e Y =>
        have hde : e = .deref := by
          obtain ⟨m, hrm, hrest⟩ := Read.split hw.readback
          obtain rfl := Read.det hrm hm
          obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrest
          cases e with
          | deref => rfl
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
        subst hde
        obtain ⟨w, hww', hmr⟩ := Write.through_mutBorrow_m1w3 hrev hm
        have hrY : Read w' Y x := by
          obtain ⟨m, hrm, hrest⟩ := Read.split hw.readback
          obtain rfl := Read.det hrm hm
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrest
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hrc
        by_cases hYX : Y <+: X
        · obtain ⟨T, rfl⟩ := hYX
          rcases hat S Y T ℓ α₀ α τ_p_0 τ_p w w' a rfl hm (Write.reverse_tuD hww' hrY)
              hww'.readback hl hG with hp | ⟨rfl, hl₀, hlift, hR⟩
          · exact .inl hp
          · rw [List.append_nil]
            exact .inr ⟨w, hmr, he.write_back_m1w3 hw hr hWS, hl₀, hlift,
              fun hp => .inr (hp.writeIn_self_m1w3.imp_right fun h => ⟨rfl, h, hR⟩)⟩
        · have hWF : ¬ S ++ .deref :: Y <+: S ++ .deref :: X := fun h' =>
            hYX ((List.prefix_append_right_inj S).mp h' |> fun h'' => by simpa using h'')
          refine .inr ⟨w, hmr, he.write_back_m1w3 hw hr hWS,
            Value.LandSubjectAt.write_tuD hl hww' hYX, fun hp => hp.write_m1w3 hw hWF hxH
              (.inr ⟨Y, u, Write.reverse_tuD hww' hrY, hww'.readback, hYX⟩),
            fun hp => (hp.write_m1w3 hw hWF hxH').imp_right .inl⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hm hWS
    have hmr : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
      rcases hn' with rfl | ⟨Z, hZ, -, -⟩
      · exact hrn'
      · exact absurd ⟨Z, hZ.symm⟩ hSW
    have hWF : ¬ W <+: S ++ .deref :: X := fun h' =>
      (List.prefix_or_prefix_of_prefix h' (List.prefix_append S (.deref :: X))).elim hWS hSW
    exact .inr ⟨w', hmr, he.write_back_m1w3 hw hr hWS, hl,
      fun hp => hp.write_m1w3 hw hWF hxH (.inl rfl),
      fun hp => (hp.write_m1w3 hw hWF hxH').imp_right .inl⟩

/-- **The promise half of `Env.P3DNext` across an update of a binding** (the promise twin of
    `Env.OuterLoansLandedDNext.update_m1w3`): each exposed borrow's subject of the new value is
    promise-landed or below a pending site, or comes from the old value's borrow at the same path
    (same lifetimes, exposed) and subject, its promise landing and its pending site (or a promise
    landing) carrying over. -/
theorem Env.TrackedCrossPromiseNext.update_m1w3 {Γh : BC.LftCtx} {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : Binder} {root out : Value}
    (h : Env.TrackedCrossPromiseNext D Δ Γh L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hTP : ∀ (k : Nat) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value) (X : PathElems) (a : Lifetime),
      Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → out.ExposedMB D S → w'.LandSubjectAt X a →
      a ∉ Φ k →
      (Value.PromiseLanded D Ω out S w' τ_p X a ∨
          Value.BelowPendingSite D Δ Γh out (S ++ .deref :: X)) ∨
        ∃ w, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root.ExposedMB D S ∧
          w.LandSubjectAt X a ∧
          (Value.PromiseLanded D Ω root S w τ_p X a → Value.PromiseLanded D Ω out S w' τ_p X a) ∧
          (Value.BelowPendingSite D Δ Γh root (S ++ .deref :: X) →
            Value.PromiseLanded D Ω out S w' τ_p X a ∨
              Value.BelowPendingSite D Δ Γh out (S ++ .deref :: X)))
    (hC : Env.ChainSubTuD Ω (Ω.update i out)) :
    Env.TrackedCrossPromiseNext D Δ Γh L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro d π x root' ℓ α₀ α τ_p_0 τ_p w' X a ho hb hr ht he hl' ha
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  have ho₀ : (Env.outFrames^[d] Ω).OutsideCurFrame π :=
    Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj
  have hb₀ : ∀ v, Ω.bindings[π.pos + Call.Env.outOffset d Ω]? = some (.named x, v) →
      (Env.outFrames^[d] Ω).bindings[π.pos]? = some (.named x, v) := fun v hv => by
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hv
  by_cases hji : π.pos + Call.Env.outOffset d Ω = i
  · rw [hji, List.getElem?_set_self hlt] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases hTP d π.projs ℓ α₀ α τ_p_0 τ_p w' X a hr he hl' ha with hn |
      ⟨w, hmr, he₀, hl₀, hlift, hpend⟩
    · exact hn.imp_left fun hp => hp.of_chain (hC a)
    · rcases h d π x root ℓ α₀ α τ_p_0 τ_p w X a ho₀ (hb₀ root (hji ▸ hget)) hmr ht he₀ hl₀
        ha with hp | hP
      · exact .inl ((hlift hp).of_chain (hC a))
      · exact (hpend hP).imp_left fun hp => hp.of_chain (hC a)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h d π x root' ℓ α₀ α τ_p_0 τ_p w' X a ho₀ (hb₀ root' hb) hr ht he hl' ha).imp_left
      fun hp => hp.of_chain (hC a)

/-! ### Writes whose subjects at or below the written node may stay pending (round m3)

The chain of the walk (`Env.PostWalkStepC`) writes a raised fold, whose own subjects are landed
or below a pending site of the new value (ABS′). These twins of `update_m1w3` and
`promiseNext_back_m1w3` admit such a pending site. -/

/-- `Env.OuterLoansLandedDNext.update_m1w3` with a new subject possibly below a pending site of
    the new value. -/
theorem Env.OuterLoansLandedDNext.update_m3w3 {Γh : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : Binder} {root out : Value}
    (h : Env.OuterLoansLandedDNext D Δ Γh Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hLL : ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), out.LandSubjectAt P α₀ → α₀ ∉ Φ k →
      (out.LandedAt D Ω P α₀ ∨ Value.BelowPendingSite D Δ Γh out P) ∨
        (root.LandSubjectAt P α₀ ∧ (root.LandedAt D Ω P α₀ → out.LandedAt D Ω P α₀) ∧
          (Value.BelowPendingSite D Δ Γh root P →
            out.LandedAt D Ω P α₀ ∨ Value.BelowPendingSite D Δ Γh out P)))
    (hC : Env.ChainSubTuD Ω (Ω.update i out)) :
    Env.OuterLoansLandedDNext D Δ Γh Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro d π x root' α₀ ho hb hl' hΦ
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  have ho₀ : (Env.outFrames^[d] Ω).OutsideCurFrame π :=
    Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj
  have hb₀ : ∀ v, Ω.bindings[π.pos + Call.Env.outOffset d Ω]? = some (.named x, v) →
      (Env.outFrames^[d] Ω).bindings[π.pos]? = some (.named x, v) := fun v hv => by
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hv
  by_cases hji : π.pos + Call.Env.outOffset d Ω = i
  · rw [hji, List.getElem?_set_self hlt] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases hLL d π.projs α₀ hl' hΦ with hL | ⟨hl₀, hlift, hpend⟩
    · exact hL.imp_left fun hL => hL.of_chain_kst (hC α₀)
    · rcases h d π x root α₀ ho₀ (hb₀ root (hji ▸ hget)) hl₀ hΦ with hL | hP
      · exact .inl ((hlift hL).of_chain_kst (hC α₀))
      · exact (hpend hP).imp_left fun hL => hL.of_chain_kst (hC α₀)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h d π x root' α₀ ho₀ (hb₀ root' hb) hl' hΦ).imp_left fun hL =>
      hL.of_chain_kst (hC α₀)

/-- **The promise read-back of a borrow not at or below the written node** (the off-node part of
    `Value.promiseNext_back_m1w3`, round m3), the subjects at or below the written node inside the
    borrow's content possibly below a pending site of the new value (`hat`). -/
theorem Value.promiseNext_back_off_m3w3 {Γh : BC.LftCtx} {E : Env} {G : Lifetime → Prop}
    {root out x u : Value} {W : PathElems} {R : Prop} (hw : Write root W x out)
    (hr : Read root W u)
    (hxH : ¬ x.HoldsLiveRes)
    (hat : ∀ (S Y T : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value) (a : Lifetime), W = S ++ .deref :: Y →
      Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → out.ExposedMB D S → Write w Y x w' →
      Read w Y u →
      w'.LandSubjectAt (Y ++ T) a → G a →
      (Value.PromiseLanded D E out S w' τ_p (Y ++ T) a ∨
          Value.BelowPendingSite D Δ Γh out (S ++ .deref :: (Y ++ T))) ∨
        (T = [] ∧ w.LandSubjectAt Y a ∧
          (Value.PromiseLanded D E root S w τ_p Y a → Value.PromiseLanded D E out S w' τ_p Y a) ∧
          R))
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} {X : PathElems} {a : Lifetime} (hWS : ¬ W <+: S)
    (hm : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) (he : out.ExposedMB D S)
    (hl : w'.LandSubjectAt X a) (hG : G a) :
    (Value.PromiseLanded D E out S w' τ_p X a ∨
        Value.BelowPendingSite D Δ Γh out (S ++ .deref :: X)) ∨
      ∃ w, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root.ExposedMB D S ∧
        w.LandSubjectAt X a ∧
        (Value.PromiseLanded D E root S w τ_p X a → Value.PromiseLanded D E out S w' τ_p X a) ∧
        (Value.BelowPendingSite D Δ Γh root (S ++ .deref :: X) →
          Value.BelowPendingSite D Δ Γh out (S ++ .deref :: X) ∨
            Value.WriteInPendingSite D Δ Γh root (S ++ .deref :: X) W ∨
              (S ++ .deref :: X = W ∧ Value.PendingSite D Δ Γh root (S ++ .deref :: X) ∧
                R)) := by
  have hrev : Write out W u root := Write.reverse_tuD hw hr
  have hxH' : x.HoldsLiveRes → ∀ n, Read root W n → n.HoldsLiveRes := fun hx => absurd hx hxH
  by_cases hSW : S <+: W
  · obtain ⟨Z, rfl⟩ := hSW
    cases Z with
    | nil => exact absurd (by simp) hWS
    | cons e Y =>
        have hde : e = .deref := by
          obtain ⟨m, hrm, hrest⟩ := Read.split hw.readback
          obtain rfl := Read.det hrm hm
          obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrest
          cases e with
          | deref => rfl
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
        subst hde
        obtain ⟨w, hww', hmr⟩ := Write.through_mutBorrow_m1w3 hrev hm
        have hrY : Read w' Y x := by
          obtain ⟨m, hrm, hrest⟩ := Read.split hw.readback
          obtain rfl := Read.det hrm hm
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrest
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hrc
        by_cases hYX : Y <+: X
        · obtain ⟨T, rfl⟩ := hYX
          rcases hat S Y T ℓ α₀ α τ_p_0 τ_p w w' a rfl hm he (Write.reverse_tuD hww' hrY)
              hww'.readback hl hG with hp | ⟨rfl, hl₀, hlift, hR⟩
          · exact .inl hp
          · rw [List.append_nil]
            exact .inr ⟨w, hmr, he.write_back_m1w3 hw hr hWS, hl₀, hlift,
              fun hp => .inr (hp.writeIn_self_m1w3.imp_right fun h => ⟨rfl, h, hR⟩)⟩
        · have hWF : ¬ S ++ .deref :: Y <+: S ++ .deref :: X := fun h' =>
            hYX ((List.prefix_append_right_inj S).mp h' |> fun h'' => by simpa using h'')
          refine .inr ⟨w, hmr, he.write_back_m1w3 hw hr hWS,
            Value.LandSubjectAt.write_tuD hl hww' hYX, fun hp => hp.write_m1w3 hw hWF hxH
              (.inr ⟨Y, u, Write.reverse_tuD hww' hrY, hww'.readback, hYX⟩),
            fun hp => (hp.write_m1w3 hw hWF hxH').imp_right .inl⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hm hWS
    have hmr : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
      rcases hn' with rfl | ⟨Z, hZ, -, -⟩
      · exact hrn'
      · exact absurd ⟨Z, hZ.symm⟩ hSW
    have hWF : ¬ W <+: S ++ .deref :: X := fun h' =>
      (List.prefix_or_prefix_of_prefix h' (List.prefix_append S (.deref :: X))).elim hWS hSW
    exact .inr ⟨w', hmr, he.write_back_m1w3 hw hr hWS, hl,
      fun hp => hp.write_m1w3 hw hWF hxH (.inl rfl),
      fun hp => (hp.write_m1w3 hw hWF hxH').imp_right .inl⟩

/-! ### A write through a fold inside a site's node keeps the site (round m3)

A folded value's BC view is its header (`Value.toBC`), so a write below a fold's field leaves
the BC view of every node above the fold unchanged (`Write.toBC_through`): a RightForget site
whose node holds that fold keeps its premises. -/

/-- A write below a field of a fold read at `Zf` keeps the BC view. -/
theorem Write.toBC_belowFold_m3w3 {N N' x : Value} {Zf Y : PathElems} {k : Nat} {T : String}
    {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hK : Read N Zf (.adt T n false hd τs vs ηs ζ φ))
    (hw : Write N (Zf ++ .field k :: Y) x N') : N'.toBC = N.toBC := by
  have hw' : Write N ((Zf ++ [.field k]) ++ Y) x N' := by simpa using hw
  obtain ⟨-, c', -, -, hwo⟩ := Write.split hw'
  exact Write.toBC_through hwo hK (by simp [Value.IsContentContainer])

/-- **A RightForget site is kept by a write below a fold inside its node.** -/
theorem Value.SiteRF.writeIn_fold_m3w3 {Γh : BC.LftCtx} {v v' x : Value} {τ : BC.Ty}
    {Q₁ Zf Y : PathElems} {k : Nat} {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hs : Value.SiteRF D Δ Γh v τ Q₁) (hw : Write v (Q₁ ++ (Zf ++ .field k :: Y)) x v')
    (hK : Read v (Q₁ ++ Zf) (.adt T n false hd τs vs ηs ζ φ))
    (hxH : x.HoldsLiveRes → ∀ m, Read v (Q₁ ++ (Zf ++ .field k :: Y)) m → m.HoldsLiveRes) :
    Value.SiteRF D Δ Γh v' τ Q₁ := by
  obtain ⟨N, ρ, σ, τQ, ΑQ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hs
  obtain ⟨N₀, N', hrN₀, hwN, hwo⟩ := Write.split hw
  obtain rfl := Read.det hrN₀ h₂
  obtain ⟨m, hrm, hKN⟩ := Read.split hK
  obtain rfl := Read.det hrm h₂
  have heq := Write.toBC_belowFold_m3w3 hKN hwN
  have hlen : ∀ e Y', Q₁ ≠ (Q₁ ++ (Zf ++ .field k :: Y)) ++ e :: Y' := fun e Y' he => by
    have := congrArg List.length he
    simp at this
  refine ⟨N', ρ, σ, τQ, ΑQ, h₁.write_tuD hw hlen (fun he => ?_) (fun _ => hxH), hwo.readback,
    h₃, by rw [heq]; exact h₄, by rw [heq]; exact h₅, h₆⟩
  have := congrArg List.length he
  simp at this

/-- **An activation site is kept by a write below a fold inside its node**: the fold lies in the
    reservation's content, whose BC view is kept. -/
theorem Value.SiteAct.writeIn_fold_m3w3 {Γh : BC.LftCtx} {v v' x : Value} {τ : BC.Ty}
    {Q₁ Zf Y : PathElems} {k : Nat} {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hs : Value.SiteAct D Δ Γh v τ Q₁) (hw : Write v (Q₁ ++ (Zf ++ .field k :: Y)) x v')
    (hK : Read v (Q₁ ++ Zf) (.adt T n false hd τs vs ηs ζ φ))
    (hxH : x.HoldsLiveRes → ∀ m, Read v (Q₁ ++ (Zf ++ .field k :: Y)) m → m.HoldsLiveRes) :
    Value.SiteAct D Δ Γh v' τ Q₁ := by
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e', ΑQ, h₁, h₂, h₃, h₄, h₅⟩ := hs
  obtain ⟨N₀, N', hrN₀, hwN, hwo⟩ := Write.split hw
  obtain rfl := Read.det hrN₀ h₂
  obtain ⟨m, hrm, hKN⟩ := Read.split hK
  obtain rfl := Read.det hrm h₂
  have hlen : ∀ e Y', Q₁ ≠ (Q₁ ++ (Zf ++ .field k :: Y)) ++ e :: Y' := fun e Y' he => by
    have := congrArg List.length he
    simp at this
  have hst := h₁.write_tuD hw hlen (fun he => by
    have := congrArg List.length he
    simp at this) (fun _ => hxH)
  cases Zf with
  | nil => cases Read.det hKN (.base rfl rfl)
  | cons e Zf' =>
      obtain ⟨c, c', hc, hwc, rfl⟩ := Write.cons_tuD hwN
      obtain ⟨c₀, hc₀, hKc⟩ := Read.cons_iff.mp hKN
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          have heq := Write.toBC_belowFold_m3w3 hKc hwc
          exact ⟨ℓ, α₀, α, τ_p, c', vis, β₀, β, τ_f, τs_l, τQ, e', ΑQ, hst, hwo.readback,
            by rw [heq]; exact h₃, h₄, h₅⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **A pending site is kept by a write below a fold inside its node**, given the site's own
    transport (`hkeep`: `Value.SiteRF.writeIn_fold_m3w3`, `Value.SiteAct.writeIn_fold_m3w3`). -/
theorem Value.BelowPendingSite.writeIn_fold_m3w3 {Γh : BC.LftCtx} {root out x v : Value}
    {τ : BC.Ty} {Q₀ Q₁ R Zf Y : PathElems} {k : Nat} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (hw : Write root (Q₀ ++ Q₁ ++ (Zf ++ .field k :: Y)) x out)
    (hanc : root.TypeAnchor D Q₀ v τ) (hs : Value.SiteAt D Δ Γh v τ Q₁)
    (hkeep : ∀ v', Write v (Q₁ ++ (Zf ++ .field k :: Y)) x v' →
      Read v (Q₁ ++ Zf) (.adt T n false hd τs vs ηs ζ φ) →
      (x.HoldsLiveRes → ∀ m, Read v (Q₁ ++ (Zf ++ .field k :: Y)) m → m.HoldsLiveRes) →
      Value.SiteAt D Δ Γh v' τ Q₁)
    (hK : Read root (Q₀ ++ Q₁ ++ Zf) (.adt T n false hd τs vs ηs ζ φ))
    (hxH : x.HoldsLiveRes → ∀ m, Read root (Q₀ ++ Q₁ ++ (Zf ++ .field k :: Y)) m →
      m.HoldsLiveRes) :
    Value.BelowPendingSite D Δ Γh out (Q₀ ++ Q₁ ++ R) := by
  have hWQ₀ : ¬ Q₀ ++ Q₁ ++ (Zf ++ .field k :: Y) <+: Q₀ := fun h => by
    have := h.length_le
    simp at this
    omega
  have hrQ₀ : Read root Q₀ v := by
    obtain ⟨_, -, hr, -⟩ := hanc
    exact hr
  obtain ⟨v', hanc', hv'⟩ := hanc.write_tuD hw hWQ₀ hxH
  refine ⟨Q₀ ++ Q₁, R, rfl, Q₀, Q₁, v', τ, rfl, hanc', ?_⟩
  rcases hv' with rfl | ⟨Z', hZ', -, hwZ⟩
  · exact hs
  · have hZ'' : Z' = Q₁ ++ (Zf ++ .field k :: Y) := by
      simpa [List.append_assoc] using hZ'.symm
    subst hZ''
    have hK' : Read root (Q₀ ++ (Q₁ ++ Zf)) (.adt T n false hd τs vs ηs ζ φ) := by
      simpa [List.append_assoc] using hK
    obtain ⟨m, hrm, hKv⟩ := Read.split hK'
    obtain rfl := Read.det hrm hrQ₀
    exact hkeep v' hwZ hKv fun hx m' hm' =>
      hxH hx m' (by simpa [List.append_assoc] using hrQ₀.append hm')

/-- **A dead-borrow-type site is kept by any write strictly inside its node**: the site reads
    its node's position and the type, not the node. -/
theorem Value.SiteDB.writeBelow_m3w3 {Γh : BC.LftCtx} {v v' x : Value} {τ : BC.Ty}
    {Q₁ Z : PathElems} (hs : Value.SiteDB D Δ Γh v τ Q₁) (hw : Write v (Q₁ ++ Z) x v')
    (hZ : Z ≠ []) (hxH : x.HoldsLiveRes → ∀ m, Read v (Q₁ ++ Z) m → m.HoldsLiveRes) :
    Value.SiteDB D Δ Γh v' τ Q₁ := by
  obtain ⟨N, τQ, σ, ΑQ, h₁, -, h₃, h₄⟩ := hs
  obtain ⟨-, N', -, -, hwo⟩ := Write.split hw
  have hlen : ∀ e Y', Q₁ ≠ (Q₁ ++ Z) ++ e :: Y' := fun e Y' he => by
    have := congrArg List.length he
    simp at this
  refine ⟨N', τQ, σ, ΑQ, h₁.write_tuD hw hlen (fun he => ?_) (fun _ => hxH), hwo.readback, h₃,
    h₄⟩
  exact absurd (by simpa using he) hZ

/-- **A pending site is kept by a write strictly inside its node**, given the site's own
    transport (`hkeep`). -/
theorem Value.BelowPendingSite.writeIn_m3w3 {Γh : BC.LftCtx} {root out x v : Value}
    {τ : BC.Ty} {Q₀ Q₁ R Z : PathElems}
    (hw : Write root (Q₀ ++ Q₁ ++ Z) x out) (hZ : Z ≠ [])
    (hanc : root.TypeAnchor D Q₀ v τ) (hs : Value.SiteAt D Δ Γh v τ Q₁)
    (hkeep : ∀ v', Write v (Q₁ ++ Z) x v' →
      (x.HoldsLiveRes → ∀ m, Read v (Q₁ ++ Z) m → m.HoldsLiveRes) →
      Value.SiteAt D Δ Γh v' τ Q₁)
    (hxH : x.HoldsLiveRes → ∀ m, Read root (Q₀ ++ Q₁ ++ Z) m → m.HoldsLiveRes) :
    Value.BelowPendingSite D Δ Γh out (Q₀ ++ Q₁ ++ R) := by
  have hWQ₀ : ¬ Q₀ ++ Q₁ ++ Z <+: Q₀ := fun h => by
    have h' := h.length_le
    simp only [List.length_append] at h'
    exact hZ (List.eq_nil_of_length_eq_zero (by omega))
  have hrQ₀ : Read root Q₀ v := by
    obtain ⟨_, -, hr, -⟩ := hanc
    exact hr
  obtain ⟨v', hanc', hv'⟩ := hanc.write_tuD hw hWQ₀ hxH
  refine ⟨Q₀ ++ Q₁, R, rfl, Q₀, Q₁, v', τ, rfl, hanc', ?_⟩
  rcases hv' with rfl | ⟨Z', hZ', -, hwZ⟩
  · exact hs
  · have hZ'' : Z' = Q₁ ++ Z := by simpa [List.append_assoc] using hZ'.symm
    subst hZ''
    exact hkeep v' hwZ fun hx m' hm' =>
      hxH hx m' (by simpa [List.append_assoc] using hrQ₀.append hm')

/-- **Holding a live reservation survives a write below a fold inside the node**: the holding
    chain (shared, fake mutable loans, conditionals, ending at a live reservation) has no fold. -/
theorem Value.HoldsLiveRes.write_belowFold_m3w3 {k : Nat} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {Y : PathElems} {x : Value} :
    ∀ {Zf : PathElems} {N N' : Value}, Read N Zf (.adt T n false hd τs vs ηs ζ φ) →
      Write N (Zf ++ .field k :: Y) x N' → N.HoldsLiveRes → N'.HoldsLiveRes
  | [], N, _, hK, _, hH => by
      obtain rfl := Read.det hK (.base rfl rfl)
      simp [Value.HoldsLiveRes] at hH
  | e :: Zf, N, _, hK, hw, hH => by
      obtain ⟨c, c', hc, hwc, rfl⟩ := Write.cons_tuD hw
      obtain ⟨c₀, hc₀, hKc⟩ := Read.cons_iff.mp hK
      rw [hc] at hc₀
      cases hc₀
      have ih := Value.HoldsLiveRes.write_belowFold_m3w3 hKc hwc
      cases N with
      | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l =>
          cases e with
          | loan =>
              cases res with
              | true => simp [Value.setChildTuD, Value.HoldsLiveRes]
              | false => simp [Value.HoldsLiveRes] at hH
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | shrLoan vis ℓ α m =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih hH
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | fakeMutLoan α m =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih hH
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | ifThenElse s b m τ₀ τ₁ =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih hH
          | var | deref | cycle | bot | field | loan => simp [Value.childAt] at hc
      | _ => simp [Value.HoldsLiveRes] at hH

/-- **A Dead-Right site is kept by a write below a fold inside its node.** -/
theorem Value.SiteDR.writeIn_fold_m3w3 {Γh : BC.LftCtx} {v v' x : Value} {τ : BC.Ty}
    {Q₁ Zf Y : PathElems} {k : Nat} {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hs : Value.SiteDR D Δ Γh v τ Q₁) (hw : Write v (Q₁ ++ (Zf ++ .field k :: Y)) x v')
    (hK : Read v (Q₁ ++ Zf) (.adt T n false hd τs vs ηs ζ φ))
    (hxH : x.HoldsLiveRes → ∀ m, Read v (Q₁ ++ (Zf ++ .field k :: Y)) m → m.HoldsLiveRes) :
    Value.SiteDR D Δ Γh v' τ Q₁ := by
  obtain ⟨N, τQ, α', τ_p', τ_c', β', X, ΑQ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := hs
  obtain ⟨N₀, N', hrN₀, hwN, hwo⟩ := Write.split hw
  obtain rfl := Read.det hrN₀ h₂
  obtain ⟨m, hrm, hKN⟩ := Read.split hK
  obtain rfl := Read.det hrm h₂
  have heq := Write.toBC_belowFold_m3w3 hKN hwN
  have hlen : ∀ e Y', Q₁ ≠ (Q₁ ++ (Zf ++ .field k :: Y)) ++ e :: Y' := fun e Y' he => by
    have := congrArg List.length he
    simp at this
  refine ⟨N', τQ, α', τ_p', τ_c', β', X, ΑQ, h₁.write_tuD hw hlen (fun he => ?_) (fun _ => hxH),
    hwo.readback, h₃.write_belowFold_m3w3 hKN hwN, h₄, h₅, h₆, h₇, h₈, by rw [heq]; exact h₉,
    h₁₀⟩
  have := congrArg List.length he
  simp at this

/-! ### ABS′ at a typing anchor (round m5, Route B)

The raise residues are reduced to ABS′'s hypotheses (`ABS.Hyp`) at a typing anchor above the
subject: `Value.landedOrSite` then gives a ⊥ (landed, `Value.BelowBotD`), a site strictly above
the subject (`Value.BelowPendingSite`), or a site at the subject's own node. -/

/-- Proof-only (round m5): **ABS′'s hypotheses for the subject of lifetime `a` at `P`**, below a
    typing anchor of `root` at `Q₀`. -/
def Value.AbsAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value) (P : PathElems)
    (a : Lifetime) : Prop :=
  BC.LftLive Γh a ∧ ∃ (Q₀ P' : PathElems) (v : Value) (τ : BC.Ty) (ΑK : BC.LftSet),
    P = Q₀ ++ P' ∧ root.TypeAnchor D Q₀ v τ ∧ ABS.Hyp D Δ Γh a ΑK v τ P'

/-- **ABS′ at a typing anchor**: deep below a ⊥, or at or below a pending site (round m6: the
    site at the subject's own node included, `Value.BelowPendingSite` widened). -/
theorem Value.AbsAt.cases_m5w3 (hD : D.WellFormed) {Γh : BC.LftCtx} {root : Value}
    {P : PathElems} {a : Lifetime} (h : Value.AbsAt D Δ Γh root P a) :
    root.BelowBotD D P ∨ Value.BelowPendingSite D Δ Γh root P := by
  obtain ⟨hl, Q₀, P', v, τ, ΑK, rfl, hanc, hH⟩ := h
  rcases (ABS.goal_all hD hl _ P' rfl τ v ΑK hH).cases with ⟨S₁, S₂, A, rfl, hb⟩ |
    ⟨Q, R, rfl, hs⟩
  · exact .inl ⟨Q₀, v, τ, S₁, S₂, A, by simp, hanc, hb⟩
  · exact .inr ⟨Q₀ ++ Q, R, by simp, Q₀, Q, v, τ, rfl, hanc, hs⟩

/-- A read through the content of a mutable borrow. -/
theorem Read.mutBorrow_content_m5w3 {out w x : Value} {S Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hm : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hr : Read w Q x) :
    Read out (S ++ .deref :: Q) x :=
  hm.append (Read.cons_iff.mpr ⟨w, rfl, hr⟩)

/-- **A typing anchor of a borrow's content is one of the value** whose folded spine reaches the
    borrow. -/
theorem Value.TypeAnchor.lift_mutBorrow_m5w3 {out w v : Value} {S Q : PathElems} {τ : BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hm : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hsp : out.FoldedSpineAlong S)
    (h : w.TypeAnchor D Q v τ) : out.TypeAnchor D (S ++ .deref :: Q) v τ := by
  obtain ⟨Q₀, hsp₀, hr, hcase⟩ := h
  have hsp' : out.FoldedSpineAlong (S ++ .deref :: Q₀) :=
    (Value.FoldedSpineAlong.append_iff_tuD hm).mpr ⟨hsp, hsp₀⟩
  refine ⟨S ++ .deref :: Q₀, hsp', Read.mutBorrow_content_m5w3 hm hr, ?_⟩
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr₀, hT, hk⟩ |
    ⟨a, τ_p', β, τ_f, c, rfl, hr₀, hτ⟩ | ⟨a, τ_p', τ_c, β, τ_f, c, rfl, hr₀, hc, hcH, hτ⟩
  · exact .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, by simp,
      Read.mutBorrow_content_m5w3 hm hr₀, hT, hk⟩
  · exact .inr (.inl ⟨a, τ_p', β, τ_f, c, by simp, Read.mutBorrow_content_m5w3 hm hr₀, hτ⟩)
  · exact .inr (.inr ⟨a, τ_p', τ_c, β, τ_f, c, by simp, Read.mutBorrow_content_m5w3 hm hr₀, hc,
      hcH, hτ⟩)

/-- A pending site of a borrow's content is one of the value. -/
theorem Value.PendingSite.lift_mutBorrow_m5w3 {Γh : BC.LftCtx} {out w : Value} {S Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hm : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hsp : out.FoldedSpineAlong S)
    (h : Value.PendingSite D Δ Γh w Q) : Value.PendingSite D Δ Γh out (S ++ .deref :: Q) := by
  obtain ⟨Q₀, Q₁, v, τ, rfl, hanc, hs⟩ := h
  exact ⟨S ++ .deref :: Q₀, Q₁, v, τ, by simp, hanc.lift_mutBorrow_m5w3 hm hsp, hs⟩

/-- A subject at or below a pending site of a borrow's content is one of the value. -/
theorem Value.BelowPendingSite.lift_mutBorrow_m5w3 {Γh : BC.LftCtx} {out w : Value}
    {S X : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hm : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hsp : out.FoldedSpineAlong S)
    (h : Value.BelowPendingSite D Δ Γh w X) :
    Value.BelowPendingSite D Δ Γh out (S ++ .deref :: X) := by
  obtain ⟨Q, R, rfl, hs⟩ := h
  exact ⟨S ++ .deref :: Q, R, by simp, hs.lift_mutBorrow_m5w3 hm hsp⟩

end BorrowCheck.LLBCA

end
