module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapVShared

/-!
# ABS′: landed or below a realization site (F6″ WP-5, statement and descent kit)

`reports/bc3-design-f6b.md` §9.1 D4 (`Value.landedOrSite`), with C1/C2 of `reports/bc3-atk-f6b.md`.
`Value.LandedOrSite D Δ Γh f τ P` is the conclusion of ABS′ for the subject `a` at `P` of the
value `f` typed (from an anchor) by `τ`:

1. landed by this anchor: a prefix of `P` reaches a ⊥ by the landing walk;
2. (RightForget site) a prefix `Q` of `P` is reached by the landing walk at a type `τQ`, the node
   `N` at `Q` is below some `σ` in `kill ρ` (`ρ` live) and forgettable inside an indirection, and
   the type `mut_loan ρ σ` of the VML that realizes the site is below `τQ`;
3. (activation site) a live reservation `RL(true)` at `Q` (`P` at or below it), reached at a
   type `τQ`, with the activation's guard data (`BC.SubtypeTF.resLoan_mutLoan_inv_ws`, third case)
   and its flipped view `mut_loan β τ_f` below `τQ` (the D-RES re-check);
4. (Dead-Right site, `reports/bc3-inv-g1p.md` option (e)) a node `N` at `Q` holding a live
   reservation (`Value.HoldsLiveRes`, fix T) typed by Subtype-ReservedLoan-Right at a dead
   reservation `α'` (its Right sub-case): realized by
   `activatedResLoanRight` with the type's parameters `(α', τ_p', τ_c', β', X)`, the ARL's view
   `res_loan(α', τ_p', τ_c', β', X)` re-checked against `τQ`;
5. (dead-borrow site, m4) a prefix `Q` of `P` reached at a type `τQ` above a dead borrow type
   `σ` (`Value.DeadBorrowTy`, the target of Subtype-MutableBorrow-Dead-Right or
   Subtype-SharedBorrow-Dead-Right): the dead borrow type absorbs the subject's loan lifetime as a
   ⊥ does; `σ` is re-checked against `τQ` (Subtype-ReservedBorrow-Right may wrap it).

The design's nested-fold disjunct is not needed: ABS′ reads a folded field at the header its
derivation assigns (`reports/bc3-w2-r46.md` §3, `reports/bc3-inv-hhid.md`).

Corrections to the design's D4 statement (`reports/bc3-w2-r45.md` §1):
- the sites are located by the landing walk (`Value.StructAtD D true f τ Q τQ`), not by
  `BC.Ty.StructAt τ (toBCS Q) …`: a site's prefix `Q` lies on a loan spine, which may cross
  value-level and type-level loans, and `BC.Ty.StructAt` crosses neither;
- the type `τQ` at a site is any type the realized node is re-checked against (the VML's
  `mut_loan ρ σ`, the flipped RL's `mut_loan β τ_f` below it), not only `mut_loan ρ σ`: an
  activation may be followed by right rules (Subtype-SharedLoan-Right, -ReservedLoan-Right, …) in
  the derivation at the reservation, and the walk does not enter a live reservation's type-level
  layers;
- the index at a site is existential (`ΑQ`): along a loan spine it is filtered at reserved loans
  and extended at type-level shared loans, which `BC.Ty.alphaS` (structural steps only) does
  not track.

The descent kit (`Value.LandedOrSite.descend` and its instances) lifts the conclusion for a child to
its parent along one walk step. ABS′ itself (`Value.landedOrSite`) is proved in
`LandingSiteAbs.lean`. Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only: a dead borrow type, the target of Subtype-MutableBorrow-Dead-Right and
    Subtype-SharedBorrow-Dead-Right: `&α mut (τ_p | τ_c)` or `&α τ` with `α` dead in `Γ`. -/
def Value.DeadBorrowTy (Γ : BC.LftCtx) (σ : BC.Ty) : Prop :=
  (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty), BC.LftDead Γ α ∧
    σ = .mutBorrow (BC.LftVar.ofOpt α) τ_p τ_c) ∨
  ∃ (α : Option Lifetime) (τ' : BC.Ty), BC.LftDead Γ α ∧ σ = .shrBorrow (BC.LftVar.ofOpt α) τ'

/-- Proof-only: the conclusion of ABS′ (`reports/bc3-design-f6b.md` §9.1 D4, corrected as in the
    module doc). -/
def Value.LandedOrSite (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (f : Value)
    (τ : BC.Ty) (P : PathElems) : Prop :=
  (∃ (S₁ S₂ : PathElems) (A : BC.Ty), P = S₁ ++ S₂ ∧ Value.StructAtD D true f τ S₁ (.bot A)) ∨
  (∃ (Q R : PathElems) (N : Value) (ρ : Lifetime) (σ τQ : BC.Ty) (ΑQ : BC.LftSet),
    P = Q ++ R ∧ Value.StructAtD D true f τ Q τQ ∧ Read f Q N ∧ BC.LftLive Γh ρ ∧
    BC.Subtype D Δ.toBC (Γh.killOpt (some ρ)) ΑQ N.toBC σ ∧
    BC.Forgettable D Δ.toBC Γh ΑQ true N.toBC ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) τQ) ∨
  (∃ (Q R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
      (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
      (τs_l : List BC.Ty) (τQ e : BC.Ty) (ΑQ : BC.LftSet),
    P = Q ++ R ∧ Value.StructAtD D true f τ Q τQ ∧
    Read f Q (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) ∧
    BC.Subtype D Δ.toBC Γh (BC.LftSet.filterLe Γh α ΑQ) v_c.toBC e ∧
    BC.Forgettable D Δ.toBC Γh ∅ false (.mutBorrow none τ_p e) ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ (.mutLoan β (latestFuture τ_f τs_l)) τQ) ∨
  (∃ (Q R : PathElems) (N : Value) (τQ : BC.Ty) (α' : Option Lifetime) (τ_p' τ_c' : BC.Ty)
      (β' : Option Lifetime) (X : BC.Ty) (ΑQ : BC.LftSet),
    P = Q ++ R ∧ Value.StructAtD D true f τ Q τQ ∧ Read f Q N ∧ N.HoldsLiveRes ∧
    BC.LftDead Γh α' ∧ BC.Compat D τ_p' τ_c' ∧ BC.Compat D τ_c' X ∧
    BC.Ty.WellFormed D Δ.toBC τ_p' ∧ BC.Ty.WellFormed D Δ.toBC τ_c' ∧
    BC.Subtype D Δ.toBC Γh ΑQ N.toBC (.mutLoan (BC.LftVar.ofOpt β') X) ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ
      (.resLoan (BC.LftVar.ofOpt α') τ_p' τ_c' (BC.LftVar.ofOpt β') X) τQ) ∨
  (∃ (Q R : PathElems) (N : Value) (τQ σ : BC.Ty) (ΑQ : BC.LftSet),
    P = Q ++ R ∧ Value.StructAtD D true f τ Q τQ ∧ Read f Q N ∧ Value.DeadBorrowTy Γh σ ∧
    BC.SubtypeTF D Δ.toBC Γh ΑQ σ τQ)

/-! ### `hshort`: the closure form from the constraint form (`bc3-atk-f6b.md` E1, C2) -/

/-- **A live lifetime of a constraint-closed set only outlives members of the set**: when every
    constraint of `Γ` whose shorter end satisfies `H` has a longer end satisfying `H`, a live `a`
    with `H a` is below only lifetimes satisfying `H` (a dead intermediate would make `a` dead). -/
theorem BC.LftLe.of_closed_live {Γ : BC.LftCtx} {H : Lifetime → Prop}
    (hcl : ∀ c ∈ Γ.constraints, H c.shorter → H c.longer) :
    ∀ {α β : Option Lifetime}, BC.LftLe Γ α β → ∀ y, α = some y → H y → BC.LftLive Γ y →
      ∃ z, β = some z ∧ H z ∧ BC.LftLive Γ z := by
  intro α β h
  induction h with
  | refl he =>
      intro y hy hH hl
      exact ⟨y, he ▸ hy, hH, hl⟩
  | @assum s l hc =>
      intro y hy hH _
      cases hy
      exact ⟨l, rfl, hcl _ hc hH, (Γ.liveValid _ hc).2⟩
  | trans _ _ ih₁ ih₂ =>
      intro y hy hH hl
      obtain ⟨z, rfl, hz, hzl⟩ := ih₁ y hy hH hl
      exact ih₂ z rfl hz hzl
  | deadLe hd =>
      intro y hy _ hl
      subst hy
      cases hd with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq hn => cases hα_eq; exact absurd hl hn

/-- **`hshort`, closure form** (the hypothesis ABS′ uses): a live `a` in a constraint-closed set
    `H` outlives no lifetime of `L` but itself, when `L` meets `H` only at `a`. With
    `H := (· ∈ Ω.hidden)` this is C2's second form: the shorter-`a` constraints have hidden longer
    ends, and hidden shorter ends have hidden longer ends (E1); the walked types name no hidden
    lifetime other than `a`. -/
theorem hshort_of_closed {Γ : BC.LftCtx} {H : Lifetime → Prop}
    (hcl : ∀ c ∈ Γ.constraints, H c.shorter → H c.longer) {a : Lifetime} (ha : H a)
    (hlive : BC.LftLive Γ a) {L : Finset Lifetime} (hLH : ∀ x ∈ L, H x → x = a) :
    ∀ x ∈ L, BC.LftLe Γ (some a) (some x) → x = a := by
  intro x hx hle
  obtain ⟨z, hz, hHz, -⟩ := BC.LftLe.of_closed_live hcl hle a rfl ha hlive
  cases hz
  exact hLH x hx hHz

/-! ### The landing walk at a reserved type read through its mutable view -/

/-- **A landing walk at `&β mut (τ_f | τ_p)` is one at `res_borrow(α, τ_p, β, τ_f)`**
    (Subtype-ReservedBorrow-Right): the mutable-borrow step becomes the reserved-borrow step, or
    the walk stops at the type itself (value-level steps only). -/
theorem Value.StructAtD.resBorrow_of_mutBorrow {α β : Option BC.LftVar} {τ_f τ_p : BC.Ty}
    {g : Value} {τ : BC.Ty} {Y : PathElems} {u : BC.Ty}
    (h : Value.StructAtD D true g τ Y u) : τ = .mutBorrow β τ_f τ_p →
    Value.StructAtD D true g (.resBorrow α τ_p β τ_f) Y u ∨
      (u = .mutBorrow β τ_f τ_p ∧
        Value.StructAtD D true g (.resBorrow α τ_p β τ_f) Y (.resBorrow α τ_p β τ_f)) := by
  induction h with
  | nil => intro hτ; subst hτ; exact .inr ⟨rfl, .nil⟩
  | tyIte | botBelow | tyMutLoan | tyShrLoan | tyMutLoanE | tyShrLoanE | tyResLoan | resLoanCur
  | ite | box | resBorrow | tuple | cons | adt | variants => intro hτ; cases hτ
  | vField _ _ hty => intro hτ; subst hτ; cases hty
  | vLoan hc hsp hres _ ih =>
      intro hτ
      rcases ih hτ with h' | ⟨hu, h'⟩
      · exact .inl (.vLoan hc hsp hres h')
      · exact .inr ⟨hu, .vLoan hc hsp hres h'⟩
  | vIte _ ih =>
      intro hτ
      rcases ih hτ with h' | ⟨hu, h'⟩
      · exact .inl (.vIte h')
      · exact .inr ⟨hu, .vIte h'⟩
  | mutBorrow hw _ =>
      intro hτ
      simp only [BC.Ty.mutBorrow.injEq] at hτ
      obtain ⟨-, -, rfl⟩ := hτ
      exact .inl (.resBorrow rfl hw)

namespace Value.LandedOrSite

variable {Γh : BC.LftCtx} {a : Lifetime}

/-- A ⊥ type lands at the anchor itself. -/
theorem of_bot {f : Value} {A : BC.Ty} {P : PathElems} :
    Value.LandedOrSite D Δ Γh f (.bot A) P :=
  .inl ⟨[], P, A, rfl, .nil⟩

/-- A dead borrow type (the target of a Dead-Right step) is a dead-borrow site at the anchor
    itself. -/
theorem of_deadBorrow {f : Value} {σ : BC.Ty} {P : PathElems} (hσ : Value.DeadBorrowTy Γh σ) :
    Value.LandedOrSite D Δ Γh f σ P :=
  .inr (.inr (.inr (.inr ⟨[], P, f, σ, σ, ∅, rfl, .nil, .base rfl rfl, hσ, .refl rfl⟩)))

/-- **The conclusion is kept by any rewrite of the walk's start** that maps every landing walk of
    `f` at `τ` to one of `f'` at `τ'` along the same path (`hw`), keeping the reads (`f' = f`). -/
theorem retype {f : Value} {τ τ' : BC.Ty} {P : PathElems}
    (hw : ∀ X u, Value.StructAtD D true f τ X u → Value.StructAtD D true f τ' X u)
    (h : Value.LandedOrSite D Δ Γh f τ P) : Value.LandedOrSite D Δ Γh f τ' P := by
  rcases h with ⟨S₁, S₂, A, hP, hs⟩ | ⟨Q, R, N, ρ, σ, τQ, ΑQ, hP, hs, hr, hρ, hk, hfg, hc⟩ |
      ⟨Q, R, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e, ΑQ, hP, hs, hr, h₁, h₂, h₃⟩ |
      ⟨Q, R, N, τQ, α', τ_p', τ_c', β', X, ΑQ, hP, hs, hr, hN, hc⟩ |
      ⟨Q, R, N, τQ, σ, ΑQ, hP, hs, hr, hσ, hc⟩
  · exact .inl ⟨S₁, S₂, A, hP, hw _ _ hs⟩
  · exact .inr (.inl ⟨Q, R, N, ρ, σ, τQ, ΑQ, hP, hw _ _ hs, hr, hρ, hk, hfg, hc⟩)
  · exact .inr (.inr (.inl ⟨Q, R, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e, ΑQ, hP,
      hw _ _ hs, hr, h₁, h₂, h₃⟩))
  · exact .inr (.inr (.inr (.inl ⟨Q, R, N, τQ, α', τ_p', τ_c', β', X, ΑQ, hP, hw _ _ hs, hr,
      hN, hc⟩)))
  · exact .inr (.inr (.inr (.inr ⟨Q, R, N, τQ, σ, ΑQ, hP, hw _ _ hs, hr, hσ, hc⟩)))

/-- Through a type-level mutable loan layer (landing). -/
theorem tyMutLoan {f : Value} {α : Option BC.LftVar} {τ : BC.Ty} {P : PathElems}
    (h : Value.LandedOrSite D Δ Γh f τ P) :
    Value.LandedOrSite D Δ Γh f (.mutLoan α τ) P :=
  h.retype fun _ _ hs => .tyMutLoan rfl hs

/-- Through a type-level shared loan layer (landing). -/
theorem tyShrLoan {f : Value} {α : Option BC.LftVar} {τ : BC.Ty} {P : PathElems}
    (h : Value.LandedOrSite D Δ Γh f τ P) :
    Value.LandedOrSite D Δ Γh f (.shrLoan α τ) P :=
  h.retype fun _ _ hs => .tyShrLoan rfl hs

/-- Through a reserved-loan type at a value holding no live reservation (its future type). -/
theorem tyResLoan {f : Value} {α β : Option BC.LftVar} {τ_p τ_c τ_f : BC.Ty} {P : PathElems}
    (hres : ¬ f.HoldsLiveRes) (h : Value.LandedOrSite D Δ Γh f τ_f P) :
    Value.LandedOrSite D Δ Γh f (.resLoan α τ_p τ_c β τ_f) P :=
  h.retype fun _ _ hs => .tyResLoan rfl hres hs

/-- **One step down the walk**: the conclusion for a child `w` of `f` at `e`, typed `τ'`, lifts to
    `f` at `τ` when every landing walk of `w` at `τ'` extends to one of `f` at `τ` through `e`
    (`hstep`). -/
theorem descend {f w : Value} {e : PathElem} {τ τ' : BC.Ty} {P : PathElems}
    (hc : f.childAt e = some w)
    (hstep : ∀ X u, Value.StructAtD D true w τ' X u → Value.StructAtD D true f τ (e :: X) u)
    (h : Value.LandedOrSite D Δ Γh w τ' P) :
    Value.LandedOrSite D Δ Γh f τ (e :: P) := by
  have hrd : ∀ {Q : PathElems} {N : Value}, Read w Q N → Read f (e :: Q) N := fun hr =>
    Read.cons_iff.mpr ⟨w, hc, hr⟩
  rcases h with ⟨S₁, S₂, A, rfl, hs⟩ | ⟨Q, R, N, ρ, σ, τQ, ΑQ, rfl, hs, hr, hρ, hk, hfg, hc⟩ |
      ⟨Q, R, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e', ΑQ, rfl, hs, hr, h₁, h₂, h₃⟩ |
      ⟨Q, R, N, τQ, α', τ_p', τ_c', β', X, ΑQ, rfl, hs, hr, hN, hc⟩ |
      ⟨Q, R, N, τQ, σ, ΑQ, rfl, hs, hr, hσ, hc⟩
  · exact .inl ⟨e :: S₁, S₂, A, rfl, hstep _ _ hs⟩
  · exact .inr (.inl ⟨e :: Q, R, N, ρ, σ, τQ, ΑQ, rfl, hstep _ _ hs, hrd hr, hρ, hk, hfg, hc⟩)
  · exact .inr (.inr (.inl ⟨e :: Q, R, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e', ΑQ,
      rfl, hstep _ _ hs, hrd hr, h₁, h₂, h₃⟩))
  · exact .inr (.inr (.inr (.inl ⟨e :: Q, R, N, τQ, α', τ_p', τ_c', β', X, ΑQ, rfl,
      hstep _ _ hs, hrd hr, hN, hc⟩)))
  · exact .inr (.inr (.inr (.inr ⟨e :: Q, R, N, τQ, σ, ΑQ, rfl, hstep _ _ hs, hrd hr, hσ,
      hc⟩)))

/-- Into the content of a loan node that is no live reservation, keeping the type (`vLoan`). -/
theorem vLoan {f w : Value} {τ : BC.Ty} {P : PathElems} (hc : f.childAt .loan = some w)
    (hres : ¬ f.IsLiveRes) (h : Value.LandedOrSite D Δ Γh w τ P) :
    Value.LandedOrSite D Δ Γh f τ (.loan :: P) :=
  h.descend hc fun _ _ hs => .vLoan hc (fun h => Bool.noConfusion h) hres hs

/-- Into the content of a live reservation at a reserved-loan type, at its current type. -/
theorem resLoanCur {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp : BC.Ty} {w : Value}
    {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τf : BC.Ty} {τs : List BC.Ty}
    {α' : Option BC.LftVar} {τ_p τ_c : BC.Ty} {β' : Option BC.LftVar} {τ_f : BC.Ty}
    {P : PathElems} (h : Value.LandedOrSite D Δ Γh w τ_c P) :
    Value.LandedOrSite D Δ Γh (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs)
      (.resLoan α' τ_p τ_c β' τ_f) (.loan :: P) :=
  h.descend rfl fun _ _ hs => .resLoanCur rfl hs

/-- Into a box. -/
theorem box {w : Value} {τ : BC.Ty} {P : PathElems} (h : Value.LandedOrSite D Δ Γh w τ P) :
    Value.LandedOrSite D Δ Γh (.box w) (.box τ) (.deref :: P) :=
  h.descend rfl fun _ _ hs => .box hs

/-- Into the current of a mutable borrow at a mutable-borrow type. -/
theorem mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty}
    {w : Value} {β : Option BC.LftVar} {τ_p τ_c : BC.Ty} {P : PathElems}
    (h : Value.LandedOrSite D Δ Γh w τ_c P) :
    Value.LandedOrSite D Δ Γh (.mutBorrow ℓ α₀ α τp0 τp w) (.mutBorrow β τ_p τ_c) (.deref :: P) :=
  h.descend rfl fun _ _ hs => .mutBorrow hs

/-- Into the current of a mutable borrow at a reserved-borrow type. -/
theorem resBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty}
    {w : Value} {α' : Option BC.LftVar} {τ_c : BC.Ty} {β : Option BC.LftVar} {τ_f : BC.Ty}
    {P : PathElems} (h : Value.LandedOrSite D Δ Γh w τ_c P) :
    Value.LandedOrSite D Δ Γh (.mutBorrow ℓ α₀ α τp0 τp w) (.resBorrow α' τ_c β τ_f)
      (.deref :: P) :=
  h.descend rfl fun _ _ hs => .resBorrow rfl hs

/-- Into a tuple field. -/
theorem tuple {ws : List Value} {τs : List BC.Ty} {i : Nat} {w : Value} {τ : BC.Ty}
    {P : PathElems} (hw : ws[i]? = some w) (hτ : τs[i]? = some τ)
    (h : Value.LandedOrSite D Δ Γh w τ P) :
    Value.LandedOrSite D Δ Γh (.tuple ws) (.tuple τs) (.field i :: P) :=
  h.descend (by simpa [Value.childAt] using hw) fun _ _ hs => .tuple hw hτ hs

/-- Into a field of an ADT value at a constructor type. -/
theorem cons {T : String} {n : Nat} {c : Bool} {hd : Option AdtHeader} {τs' : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {τs υs : List BC.Ty} {k : Nat} {w : Value} {υ : BC.Ty} {P : PathElems}
    (hw : vs[k]? = some w) (hυ : υs[k]? = some υ) (h : Value.LandedOrSite D Δ Γh w υ P) :
    Value.LandedOrSite D Δ Γh (.adt T n c hd τs' vs ηs ζ φ) (.cons T n τs υs) (.field k :: P) :=
  h.descend (by simpa [Value.childAt] using hw) fun _ _ hs => .cons hw hυ hs

/-- Into a field of an ADT value at an ADT type (the field type its header assigns). -/
theorem adt {T : String} {n : Nat} {c : Bool} {hd : Option AdtHeader} {τs' : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl}
    {αsT : List (Option Lifetime)} {τsT : List BC.Ty} {k : Nat} {w : Value} {τ : BC.Ty}
    {P : PathElems} (hT : D.HasTypeDecl T T_d) (hw : vs[k]? = some w)
    (hτ : (T_d.fieldTypesExists n αsT τsT (if c then [] else ηs.map some))[k]? = some τ)
    (h : Value.LandedOrSite D Δ Γh w τ P) :
    Value.LandedOrSite D Δ Γh (.adt T n c hd τs' vs ηs ζ φ)
      (.adt T (αsT.map BC.LftVar.ofOpt) τsT) (.field k :: P) :=
  h.descend (by simpa [Value.childAt] using hw) fun _ _ hs => .adt hT hw hτ hs

/-- Into the branch a conditional value holds, at a conditional type. -/
theorem ite {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ' τ₀ τ₁ : BC.Ty} {P : PathElems}
    (h : Value.LandedOrSite D Δ Γh w (if b then τ₀ else τ₁) P) :
    Value.LandedOrSite D Δ Γh (.ifThenElse s b w τ_i_0 τ') (.ifThenElse s τ₀ τ₁)
      (.ifThenElse :: P) :=
  h.descend rfl fun _ _ hs => .ite hs

/-- Into the branch a conditional value holds, keeping the type. -/
theorem vIte {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ' τ : BC.Ty} {P : PathElems}
    (h : Value.LandedOrSite D Δ Γh w τ P) :
    Value.LandedOrSite D Δ Γh (.ifThenElse s b w τ_i_0 τ') τ (.ifThenElse :: P) :=
  h.descend rfl fun _ _ hs => .vIte hs

/-- **Through Subtype-ReservedBorrow-Right**: the conclusion at `&β mut (τ_f | τ_p)` holds at
    `res_borrow(α, τ_p, β, τ_f)`; a site stopping at the mutable view is re-checked through the
    rule. -/
theorem resBorrowRight {f : Value} {α β : Option Lifetime} {τ_f τ_p : BC.Ty} {P : PathElems}
    (hwf : BC.Ty.WellFormed D Δ.toBC τ_f)
    (h : Value.LandedOrSite D Δ Γh f (.mutBorrow β τ_f τ_p) P) :
    Value.LandedOrSite D Δ Γh f (.resBorrow α τ_p β τ_f) P := by
  rcases h with ⟨S₁, S₂, A, hP, hs⟩ | ⟨Q, R, N, ρ, σ, τQ, ΑQ, hP, hs, hr, hρ, hk, hfg, hc⟩ |
      ⟨Q, R, ℓ, α₀, α', τ_p', v_c, vis, β₀, β', τ_f', τs_l, τQ, e, ΑQ, hP, hs, hr, h₁, h₂, h₃⟩ |
      ⟨Q, R, N, τQ, α', τ_p', τ_c', β', X, ΑQ, hP, hs, hr, hN, hc⟩ |
      ⟨Q, R, N, τQ, σ, ΑQ, hP, hs, hr, hσ, hc⟩
  · rcases hs.resBorrow_of_mutBorrow (α := α) rfl with hs' | ⟨hu, -⟩
    · exact .inl ⟨S₁, S₂, A, hP, hs'⟩
    · cases hu
  · rcases hs.resBorrow_of_mutBorrow (α := α) rfl with hs' | ⟨rfl, hs'⟩
    · exact .inr (.inl ⟨Q, R, N, ρ, σ, τQ, ΑQ, hP, hs', hr, hρ, hk, hfg, hc⟩)
    · exact .inr (.inl ⟨Q, R, N, ρ, σ, _, ΑQ, hP, hs', hr, hρ, hk, hfg,
        .resBorrowRight rfl hc hwf⟩)
  · rcases hs.resBorrow_of_mutBorrow (α := α) rfl with hs' | ⟨rfl, hs'⟩
    · exact .inr (.inr (.inl ⟨Q, R, ℓ, α₀, α', τ_p', v_c, vis, β₀, β', τ_f', τs_l, τQ, e, ΑQ,
        hP, hs', hr, h₁, h₂, h₃⟩))
    · exact .inr (.inr (.inl ⟨Q, R, ℓ, α₀, α', τ_p', v_c, vis, β₀, β', τ_f', τs_l, _, e, ΑQ,
        hP, hs', hr, h₁, h₂, .resBorrowRight rfl h₃ hwf⟩))
  · rcases hs.resBorrow_of_mutBorrow (α := α) rfl with hs' | ⟨rfl, hs'⟩
    · exact .inr (.inr (.inr (.inl ⟨Q, R, N, τQ, α', τ_p', τ_c', β', X, ΑQ, hP, hs', hr, hN,
        hc⟩)))
    · obtain ⟨hd, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hc
      exact .inr (.inr (.inr (.inl ⟨Q, R, N, _, α', τ_p', τ_c', β', X, ΑQ, hP, hs', hr, hN,
        hd, h₁, h₂, h₃, h₄, h₅, .resBorrowRight rfl h₆ hwf⟩)))
  · rcases hs.resBorrow_of_mutBorrow (α := α) rfl with hs' | ⟨rfl, hs'⟩
    · exact .inr (.inr (.inr (.inr ⟨Q, R, N, τQ, σ, ΑQ, hP, hs', hr, hσ, hc⟩)))
    · exact .inr (.inr (.inr (.inr ⟨Q, R, N, _, σ, ΑQ, hP, hs', hr, hσ,
        .resBorrowRight rfl hc hwf⟩)))

/-- **The Dead-Right case at a live reservation** (`reports/bc3-inv-g1p.md` option (e), the former
    G1′ branch): a live `RL(true)` typed at `res_loan(α', τ_p', τ_c', β', X)` by
    Subtype-ReservedLoan-Right (`α'` dead, the inner `RL ≤ mut_loan β' X`) is a site at itself. The
    inner derivation is inverted (`BC.SubtypeTF.resLoan_mutLoan_inv_ws`): RightForget at a live `β'`
    is the RightForget site (2a), the activation the activation site (2b), each re-checked through
    the rule; the Right case (and RightForget at an empty or dead `β'`) is the Dead-Right site
    (2c). -/
theorem liveRes_resLoanRight {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty}
    {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {Α : BC.LftSet} {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty}
    {P : PathElems} (hdead : BC.LftDead Γh α') (hc₁ : BC.Compat D τ_p' τ_c')
    (hc₂ : BC.Compat D τ_c' X) (hwp : BC.Ty.WellFormed D Δ.toBC τ_p')
    (hwc : BC.Ty.WellFormed D Δ.toBC τ_c')
    (hinner : BC.SubtypeTF D Δ.toBC Γh Α (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC
      (.mutLoan (BC.LftVar.ofOpt β') X)) :
    Value.LandedOrSite D Δ Γh (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
      (.resLoan (BC.LftVar.ofOpt α') τ_p' τ_c' (BC.LftVar.ofOpt β') X) P := by
  have hrl : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).HoldsLiveRes := trivial
  have hwrap : ∀ {σ : BC.Ty}, BC.SubtypeTF D Δ.toBC Γh Α σ (.mutLoan (BC.LftVar.ofOpt β') X) →
      BC.SubtypeTF D Δ.toBC Γh Α σ
        (.resLoan (BC.LftVar.ofOpt α') τ_p' τ_c' (BC.LftVar.ofOpt β') X) := fun h' =>
    .resLoanRight (α := α') (β := β') (by simp) hdead hc₁ hc₂ (by simpa using h') hwp hwc
  have site2c : Value.LandedOrSite D Δ Γh (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
      (.resLoan (BC.LftVar.ofOpt α') τ_p' τ_c' (BC.LftVar.ofOpt β') X) P :=
    .inr (.inr (.inr (.inl ⟨[], P, _, _, α', τ_p', τ_c', β', X, Α, rfl, .nil, .base rfl rfl,
      hrl, hdead, hc₁, hc₂, hwp, hwc, hinner.toSubtype, .refl rfl⟩)))
  have hinv := BC.SubtypeTF.resLoan_mutLoan_inv_ws (ρ := β') (by simpa using hinner)
    ⟨α, β, τ_p, v_c.toBC, latestFuture τ_f τs, by simp [Value.toBC]⟩
  rcases hinv with - | ⟨hk, hfg⟩ |
      ⟨α₁, β₁, τ_p₁, τ_c₁, τ_f₁, e, hσ, -, -, hsub, -, hfg, hrest, -⟩
  · exact site2c
  · cases β' with
    | none => exact site2c
    | some r =>
        by_cases hr : BC.LftLive Γh r
        · refine .inr (.inl ⟨[], P, _, r, X, _, Α, rfl, .nil, .base rfl rfl, hr,
            hk.toSubtype, hfg, hwrap (.refl rfl)⟩)
        · exact site2c
  · simp only [Value.toBC, BC.Ty.resLoan.injEq] at hσ
    obtain ⟨hα₁, rfl, rfl, hβ₁, rfl⟩ := hσ
    have hα₁' : α₁ = α := by
      have := congrArg BC.LftVar.toFree? hα₁
      simpa [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] using this.symm
    have hβ₁' : β₁ = β := by
      have := congrArg BC.LftVar.toFree? hβ₁
      simpa [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] using this.symm
    subst hα₁' hβ₁'
    exact .inr (.inr (.inl ⟨[], P, ℓ, α₀, α₁, τ_p, v_c, vis, β₀, β₁, τ_f, τs, _, e, Α, rfl, .nil,
      .base rfl rfl, by simpa using hsub, by simpa using hfg,
      hwrap (by simpa using hrest)⟩))

end Value.LandedOrSite

end BorrowCheck.LLBCA

end
