module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.G1bInt368

@[expose] public section

/-! # V1-R4: G1b-INT by a target-side shared-loan wrap (round m389B)

Proof-only. Round m382B reduced G1b-INT at a nested activated node of an activated site to five
BC-level statements (`Env.G1bResidues_m382B`): an intermediate future (current) `τ''` between the
node's stored type and the descent's target such that the new re-check target hides the subject.
Round m368I's witness replaces a node of the subject's TYPE path, which needs the path through
`res_loan` and folded-ADT types. Here the index disagreement between the node's own index `ΑC`
and the descent's `Αn` is removed directly: the witness is the descent's OWN target wrapped in
shared loans of the live members of `Αn`,

  `τ'' := shr_loan ρ₁ (… shr_loan ρ_k τ')`, `{ρ_i} = Αn ∖ dead`,

so that `τ ≤ τ''` at `ΑC` (Subtype-SharedLoan-Right k times: `τ ≤ τ'` at `Αn` holds at
`ΑC ∪ {ρ_i}`, `Subtype.retarget_alpha`) and `τ'' ≤ τ'` at `Αn` (Subtype-SharedLoan-Subsumed k
times). Shared loans are walked without a kill, so `τ''` sees exactly what `τ'` sees. For the
forgettability outcome the witness is `shr_loan ρ₁ (… ⊥ τ)` (the wrap makes `⊥ τ` reachable at
`ΑC`, its shared loans are subsumed at the stored forgettability index).

* `shrWrap_m389B` and its kit: `shrWrap_right_m389B`, `shrWrap_subsumed_m389B`, `shrWrap_wf_m389B`,
  `shrWrap_valid_m389B`, `shrWrap_compat_m389B`, `shrWrap_forget_m389B`, `shrWrap_walk_m389B`,
  `shrWrap_hid_m389B`;
* the walk transfers `sees_*_m389B`;
* the witnesses: `g1bFuture_m389B`, `g1bFutureB_m389B`, `g1bForget_m389B`, `g1bLeftL_m389B`,
  `g1bLeftB_m389B`. -/

namespace BorrowCheck.BC

open BorrowCheck.LLBCA.HidingShapes

variable {D : DeclCtx}

/-! ## The shared-loan wrap -/

/-- Proof-only (round m389B): `shr_loan ρ₁ (… shr_loan ρ_k X)`. -/
def shrWrap_m389B : List (Option Lifetime) → Ty → Ty
  | [], X => X
  | ρ :: L, X => .shrLoan (LftVar.ofOpt ρ) (shrWrap_m389B L X)

/-- Subtype-SharedLoan-Right along the wrap: the index grows by the wrapped lifetimes. -/
theorem shrWrap_right_m389B {Δ : TyVarCtx} {Γ : LftCtx} {X Y : Ty} :
    ∀ (L : List (Option Lifetime)) {Α : LftSet}, Subtype D Δ Γ (Α ∪ L.toFinset) X Y →
      Subtype D Δ Γ Α X (shrWrap_m389B L Y)
  | [], Α, h => by simpa [shrWrap_m389B] using h
  | ρ :: L, Α, h => by
      refine SubtypeM.shrLoanRight (α := ρ)
        (by rw [shrWrap_m389B, LftVar.monadLift_eq_ofOpt]) ?_
      refine shrWrap_right_m389B L (Subtype.mono_alpha h ?_)
      intro x hx
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_singleton]
        at hx ⊢
      tauto

/-- Subtype-SharedLoan-Subsumed along the wrap, at an index holding the wrapped lifetimes. -/
theorem shrWrap_subsumed_m389B {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {Y Y' : Ty}
    (h : SubtypeTF D Δ Γ Α Y Y') :
    ∀ (L : List (Option Lifetime)), (∀ ρ ∈ L, ρ ∈ Α) →
      SubtypeTF D Δ Γ Α (shrWrap_m389B L Y) Y'
  | [], _ => h
  | ρ :: L, hL =>
      .shrLoanSubsumed (α := ρ) (β := ρ) (by rw [shrWrap_m389B, LftVar.monadLift_eq_ofOpt]) rfl
        (hL ρ List.mem_cons_self) LftLe.refl
        (shrWrap_subsumed_m389B h L (fun x hx => hL x (List.mem_cons_of_mem _ hx)))

/-- The wrap of a well-formed type is well formed. -/
theorem shrWrap_wf_m389B {Δ : TyVarCtx} {Y : Ty} (h : Y.WellFormed D Δ) :
    ∀ (L : List (Option Lifetime)), (shrWrap_m389B L Y).WellFormed D Δ
  | [] => h
  | ρ :: L => .shrLoan (α := ρ) (by rw [shrWrap_m389B, LftVar.monadLift_eq_ofOpt])
      (shrWrap_wf_m389B h L)

/-- The wrap of a valid type by valid lifetimes is valid. -/
theorem shrWrap_valid_m389B {Γ : LftCtx} {Y : Ty} (h : Y.ValidLifetimes Γ) :
    ∀ (L : List (Option Lifetime)), (∀ ρ ∈ L, LftValid Γ ρ) →
      (shrWrap_m389B L Y).ValidLifetimes Γ
  | [], _ => h
  | ρ :: L, hL => Ty.ValidLifetimes.shrLoan (α := ρ)
      (by rw [shrWrap_m389B, LftVar.monadLift_eq_ofOpt]) (hL ρ List.mem_cons_self)
      (shrWrap_valid_m389B h L (fun x hx => hL x (List.mem_cons_of_mem _ hx)))

/-- The wrap is compatible with the wrapped type. -/
theorem shrWrap_compat_m389B {Y : Ty} :
    ∀ (L : List (Option Lifetime)), Compat D (shrWrap_m389B L Y) Y
  | [] => .refl
  | ρ :: L => .shrLoan (α := ρ) (by rw [shrWrap_m389B, LftVar.monadLift_eq_ofOpt])
      (shrWrap_compat_m389B L)

/-- The wrap of a type forgettable at every index is forgettable wherever its lifetimes are
    subsumed. -/
theorem shrWrap_forget_m389B {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {X : Ty}
    (hX : ∀ Α, Forgettable D Δ Γ Α ins X) :
    ∀ (L : List (Option Lifetime)) {Α : LftSet}, (∀ ρ ∈ L, ∃ γ ∈ Α, LftLe Γ ρ γ) →
      Forgettable D Δ Γ Α ins (shrWrap_m389B L X)
  | [], Α, _ => hX Α
  | ρ :: L, Α, hL => by
      refine .shrLoan (β := ρ) (by rw [shrWrap_m389B, LftVar.monadLift_eq_ofOpt]) ?_
        (.inr (.inr (hL ρ List.mem_cons_self)))
      refine shrWrap_forget_m389B hX L (fun x hx => ?_)
      obtain ⟨γ, hγ, hle⟩ := hL x (List.mem_cons_of_mem _ hx)
      exact ⟨γ, Finset.mem_union_left _ hγ, hle⟩

/-- A walk of the wrap stops inside it (at the empty path) or is a walk of the wrapped type. -/
theorem shrWrap_walk_m389B {Γ Γe : LftCtx} {X τe : Ty} :
    ∀ (L : List (Option Lifetime)) {π : List HStep_m61D},
      WalkTo_m61D D Γ (shrWrap_m389B L X) π Γe τe →
      (π = [] ∧ Γe = Γ) ∨ WalkTo_m61D D Γ X π Γe τe
  | [], _, h => .inr h
  | ρ :: L, π, h => by
      rw [shrWrap_m389B] at h
      cases h with
      | nil => exact .inl ⟨rfl, rfl⟩
      | shrLoanL h' => exact shrWrap_walk_m389B L h'

/-- A hiding shape of the wrapped type is one of the wrap. -/
theorem shrWrap_hid_m389B {Γ : LftCtx} {X : Ty} {π : List HStep_m61D}
    (h : HidAt_m61D D Γ X π) :
    ∀ (L : List (Option Lifetime)), HidAt_m61D D Γ (shrWrap_m389B L X) π
  | [] => h
  | ρ :: L => by
      rw [shrWrap_m389B]
      exact .shrLoanL (shrWrap_hid_m389B h L)

/-- The live members of an index, listed. -/
noncomputable def liveList_m389B (Γ : LftCtx) (Α : LftSet) : List (Option Lifetime) :=
  (Α.filter (fun x => ¬ LftDead Γ x)).toList

theorem mem_liveList_m389B {Γ : LftCtx} {Α : LftSet} {ρ : Option Lifetime} :
    ρ ∈ liveList_m389B Γ Α ↔ ρ ∈ Α ∧ ¬ LftDead Γ ρ := by
  simp [liveList_m389B]

/-- A lifetime that is not dead is valid. -/
theorem LftValid.of_not_dead_m389B {Γ : LftCtx} {ρ : Option Lifetime} (h : ¬ LftDead Γ ρ) :
    LftValid Γ ρ := by
  rcases ρ with _ | ρ
  · exact (h (.emptyDead rfl)).elim
  · refine .inr ?_
    by_contra hl
    exact h (.dead rfl hl)

/-- An index retargets to its live members. -/
theorem retarget_liveList_m389B {Γ : LftCtx} {Α Α' : LftSet}
    (h : (liveList_m389B Γ Α).toFinset ⊆ Α') :
    ∀ β ∈ Α, LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ := by
  intro β hβ
  by_cases hd : LftDead Γ β
  · exact .inl hd
  · exact .inr ⟨β, h (List.mem_toFinset.mpr (mem_liveList_m389B.mpr ⟨hβ, hd⟩)), LftLe.refl⟩

/-! ## Walk transfers -/

/-- A loan layer seen through the wrap is seen without it. -/
theorem sees_mutLoan_shrWrap_m389B {Γ : LftCtx} {β : Option Lifetime} {X : Ty}
    {L : List (Option Lifetime)} {π : List HStep_m61D} {γ : Option Lifetime}
    (h : Sees_m61D D Γ (.mutLoan (LftVar.ofOpt β) (shrWrap_m389B L X)) π γ) :
    Sees_m61D D Γ (.mutLoan (LftVar.ofOpt β) X) π γ := by
  obtain ⟨Γe, τe, hw, hd⟩ := h
  cases hw with
  | nil => exact ⟨_, _, .nil, hd⟩
  | mutLoanL he hw' =>
      rcases shrWrap_walk_m389B L hw' with ⟨rfl, rfl⟩ | hw''
      · exact ⟨_, _, .mutLoanL he .nil, hd⟩
      · exact ⟨_, _, .mutLoanL he hw'', hd⟩

/-- A longer loan lifetime sees more. -/
theorem sees_mutLoan_le_m389B {Γ : LftCtx} {β β' : Option Lifetime} {X : Ty}
    {π : List HStep_m61D} {γ : Option Lifetime} (hle : LftLe Γ β β')
    (h : Sees_m61D D Γ (.mutLoan (LftVar.ofOpt β) X) π γ) :
    Sees_m61D D Γ (.mutLoan (LftVar.ofOpt β') X) π γ := by
  obtain ⟨Γe, τe, hw, hd⟩ := h
  cases hw with
  | nil => exact ⟨_, _, .nil, hd⟩
  | mutLoanL he hw' =>
      have hb := LftVar.ofOpt_inj.mp he
      subst hb
      obtain ⟨Γe', hw'', hle'⟩ := hw'.mono (Ctx.Le.kill_le hle)
      exact ⟨Γe', _, .mutLoanL rfl hw'', hle'.lftDead hd⟩

/-- A loan layer of a dead lifetime sees nothing more than its content. -/
theorem sees_mutLoan_dead_m389B {Γ : LftCtx} {β : Option Lifetime} {X : Ty}
    {π : List HStep_m61D} {γ : Option Lifetime} (hβ : LftDead Γ β)
    (h : Sees_m61D D Γ (.mutLoan (LftVar.ofOpt β) X) π γ) : Sees_m61D D Γ X π γ := by
  obtain ⟨Γe, τe, hw, hd⟩ := h
  cases hw with
  | nil => exact ⟨_, _, .nil, hd⟩
  | mutLoanL he hw' =>
      have hb := LftVar.ofOpt_inj.mp he
      subst hb
      rw [LftCtx.kill_eq_of_dead hβ] at hw'
      exact ⟨_, _, hw', hd⟩

/-- A loan layer seen is seen through a reserved loan's future. -/
theorem sees_resLoanF_m389B {Γ : LftCtx} {α : Option LftVar} {b : Option Lifetime}
    {τp τc X : Ty} {π : List HStep_m61D} {γ : Option Lifetime}
    (h : Sees_m61D D Γ (.mutLoan (LftVar.ofOpt b) X) π γ) :
    Sees_m61D D Γ (.resLoan α τp τc (LftVar.ofOpt b) X) π γ := by
  obtain ⟨Γe, τe, hw, hd⟩ := h
  cases hw with
  | nil => exact ⟨_, _, .nil, hd⟩
  | mutLoanL he hw' => exact ⟨_, _, .resLoanF he hw', hd⟩

/-- A mutable borrow seen through a wrapped current is seen through the unwrapped one, of any
    lifetime and promise, or as a reserved borrow. -/
theorem sees_mutBorrow_shrWrap_m389B {Γ : LftCtx} {β β' : Option LftVar} {f f' Y : Ty}
    {L : List (Option Lifetime)} {π : List HStep_m61D} {γ : Option Lifetime}
    (h : Sees_m61D D Γ (.mutBorrow β f (shrWrap_m389B L Y)) π γ) :
    Sees_m61D D Γ (.mutBorrow β' f' Y) π γ := by
  obtain ⟨Γe, τe, hw, hd⟩ := h
  cases hw with
  | nil => exact ⟨_, _, .nil, hd⟩
  | mutBorrow hw' =>
      rcases shrWrap_walk_m389B L hw' with ⟨rfl, rfl⟩ | hw''
      · exact ⟨_, _, .mutBorrow .nil, hd⟩
      · exact ⟨_, _, .mutBorrow hw'', hd⟩

/-- A mutable borrow seen is seen as a reserved borrow of the same current. -/
theorem sees_resBorrow_m389B {Γ : LftCtx} {β α' β' : Option LftVar} {f f' Y : Ty}
    {π : List HStep_m61D} {γ : Option Lifetime}
    (h : Sees_m61D D Γ (.mutBorrow β f Y) π γ) :
    Sees_m61D D Γ (.resBorrow α' Y β' f') π γ := by
  obtain ⟨Γe, τe, hw, hd⟩ := h
  cases hw with
  | nil => exact ⟨_, _, .nil, hd⟩
  | mutBorrow hw' => exact ⟨_, _, .resBorrow hw', hd⟩

/-! ## The witnesses -/

/-- The new re-check target of an activated reserved loan hides the subject when it does not see
    it ((C1) from the content's check). -/
theorem hid_mutLoan_m389B (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γw : LftCtx} {ΑC : LftSet}
    {β : Option Lifetime} {τf X σw : Ty} {π : List HStep_m61D} {a : Lifetime}
    (hσw : σw.WellFormed D Δ) (hle : Ctx.Le Γ Γw)
    (hty : Subtype D Δ Γ ΑC σw (.mutLoan (LftVar.ofOpt β) τf)) (ha : Subtype D Δ Γ ΑC τf X)
    (hse : Sees_m61D D Γw σw π (some a))
    (hns : ¬ Sees_m61D D Γw (.mutLoan (LftVar.ofOpt β) X) π (some a)) :
    HidAt_m61D D Γw (.mutLoan (LftVar.ofOpt β) X) π := by
  have hml : Subtype D Δ Γ ΑC (.mutLoan (LftVar.ofOpt β) τf) (.mutLoan (LftVar.ofOpt β) X) :=
    SubtypeM.mutLoan (α := β) (β := β) (by rw [LftVar.monadLift_eq_ofOpt])
      (by rw [LftVar.monadLift_eq_ofOpt]) LftLe.refl ha
  exact ((reflects_subtype_m61D hD π) Γ ΑC σw _ (SubtypeM.trans hty hml) hσw Γw (some a) hle
    hse).resolve_left hns

/-- The ARB twin of `hid_mutLoan_m389B`. -/
theorem hid_mutBorrow_m389B (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} {ΑC : LftSet}
    {β : Option Lifetime} {τf τp X σw : Ty} {π : List HStep_m61D} {a : Lifetime}
    (hσw : σw.WellFormed D Δ)
    (hty : Subtype D Δ Γ ΑC σw (.mutBorrow (LftVar.ofOpt β) τf τp))
    (ha : Subtype D Δ Γ (LftSet.filterLe Γ β ΑC) τp X)
    (hse : Sees_m61D D Γ σw π (some a))
    (hns : ¬ Sees_m61D D Γ (.mutBorrow (LftVar.ofOpt β) τf X) π (some a)) :
    HidAt_m61D D Γ (.mutBorrow (LftVar.ofOpt β) τf X) π := by
  have hmb : Subtype D Δ Γ ΑC (.mutBorrow (LftVar.ofOpt β) τf τp)
      (.mutBorrow (LftVar.ofOpt β) τf X) :=
    SubtypeM.mutBorrow (α := β) (β := β) (by rw [LftVar.monadLift_eq_ofOpt])
      (by rw [LftVar.monadLift_eq_ofOpt]) LftLe.refl .refl ha
  exact ((reflects_subtype_m61D hD π) Γ ΑC σw _ (SubtypeM.trans hty hmb) hσw Γ (some a)
    (Ctx.Le.refl Γ) hse).resolve_left hns

/-- **G1b-INT at the ReservedLoan congruence** (round m382B's `Env.G1bFutureOpen_m382B`, with the
    target future well formed and valid): `τ''_f := shr_loan(Αn ∖ dead, τ'_f)`. -/
theorem g1bFuture_m389B (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γw : LftCtx} {ΑC Αn : LftSet}
    {α' β β' : Option Lifetime} {τ'p τ'c τf τ'f σw : Ty} {π : List HStep_m61D} {a : Lifetime}
    (hσw : σw.WellFormed D Δ) (hfw : τf.WellFormed D Δ) (h'fw : τ'f.WellFormed D Δ)
    (h'fv : τ'f.ValidLifetimes Γ) (hle : Ctx.Le Γ Γw)
    (hty : Subtype D Δ Γ ΑC σw (.mutLoan (LftVar.ofOpt β) τf))
    (hf : SubtypeTF D Δ Γ Αn τf τ'f) (hβ : LftLe Γ β β')
    (hse : Sees_m61D D Γw σw π (some a))
    (hns : ¬ Sees_m61D D Γw (.resLoan (LftVar.ofOpt α') τ'p τ'c (LftVar.ofOpt β') τ'f) π
      (some a)) :
    ∃ τf'', Subtype D Δ Γ ΑC τf τf'' ∧ SubtypeTF D Δ Γ Αn τf'' τ'f ∧
      τf''.WellFormed D Δ ∧ Compat D τf τf'' ∧ τf''.ValidLifetimes Γ ∧
      ¬ Sees_m61D D Γw (.mutLoan (LftVar.ofOpt β) τf'') π (some a) ∧
      HidAt_m61D D Γw (.mutLoan (LftVar.ofOpt β) τf'') π := by
  set L := liveList_m389B Γ Αn
  have ha : Subtype D Δ Γ ΑC τf (shrWrap_m389B L τ'f) :=
    shrWrap_right_m389B L (Subtype.retarget_alpha hf.toSubtype
      (retarget_liveList_m389B Finset.subset_union_right))
  have hns' : ¬ Sees_m61D D Γw (.mutLoan (LftVar.ofOpt β) (shrWrap_m389B L τ'f)) π (some a) :=
    fun h => hns (sees_resLoanF_m389B (sees_mutLoan_le_m389B (hle.lftLe hβ)
      (sees_mutLoan_shrWrap_m389B h)))
  exact ⟨shrWrap_m389B L τ'f, ha,
    shrWrap_subsumed_m389B (.refl rfl) L (fun ρ hρ => (mem_liveList_m389B.mp hρ).1),
    shrWrap_wf_m389B h'fw L,
    (Subtype.toCompat hD hf.toSubtype hfw).trans (shrWrap_compat_m389B L).symm,
    shrWrap_valid_m389B h'fv L (fun ρ hρ => LftValid.of_not_dead_m389B (mem_liveList_m389B.mp hρ).2),
    hns', hid_mutLoan_m389B hD hσw hle hty ha hse hns'⟩

/-- **G1b-INT's ARB twin at the ReservedBorrow congruence** (round m382B's
    `Env.G1bFutureBOpen_m382B`, with the target current well formed and valid):
    `τ''_p := shr_loan(filterLe β Αn, τ'_p)`. -/
theorem g1bFutureB_m389B (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} {ΑC Αn : LftSet}
    {α' β β' : Option Lifetime} {τf τp τ'p τ'f σw : Ty} {π : List HStep_m61D} {a : Lifetime}
    (hσw : σw.WellFormed D Δ) (hpw : τp.WellFormed D Δ) (h'pw : τ'p.WellFormed D Δ)
    (h'pv : τ'p.ValidLifetimes Γ)
    (hty : Subtype D Δ Γ ΑC σw (.mutBorrow (LftVar.ofOpt β) τf τp))
    (hp : SubtypeTF D Δ Γ (LftSet.filterLe Γ β Αn) τp τ'p)
    (hse : Sees_m61D D Γ σw π (some a))
    (hns : ¬ Sees_m61D D Γ (.resBorrow (LftVar.ofOpt α') τ'p (LftVar.ofOpt β') τ'f) π (some a)) :
    ∃ τp'', Subtype D Δ Γ (LftSet.filterLe Γ β ΑC) τp τp'' ∧
      SubtypeTF D Δ Γ (LftSet.filterLe Γ β Αn) τp'' τ'p ∧
      τp''.WellFormed D Δ ∧ Compat D τp τp'' ∧ τp''.ValidLifetimes Γ ∧
      ¬ Sees_m61D D Γ (.mutBorrow (LftVar.ofOpt β) τf τp'') π (some a) ∧
      HidAt_m61D D Γ (.mutBorrow (LftVar.ofOpt β) τf τp'') π := by
  set L := (LftSet.filterLe Γ β Αn).toList
  have ha : Subtype D Δ Γ (LftSet.filterLe Γ β ΑC) τp (shrWrap_m389B L τ'p) :=
    shrWrap_right_m389B L (Subtype.mono_alpha hp.toSubtype
      (fun x hx => Finset.mem_union_right _ (by simpa [L] using hx)))
  have hns' : ¬ Sees_m61D D Γ (.mutBorrow (LftVar.ofOpt β) τf (shrWrap_m389B L τ'p)) π
      (some a) :=
    fun h => hns (sees_resBorrow_m389B
      (sees_mutBorrow_shrWrap_m389B (β' := LftVar.ofOpt β) (f' := τf) h))
  exact ⟨shrWrap_m389B L τ'p, ha,
    shrWrap_subsumed_m389B (.refl rfl) L (fun ρ hρ => Finset.mem_toList.mp hρ),
    shrWrap_wf_m389B h'pw L,
    (Subtype.toCompat hD hp.toSubtype hpw).trans (shrWrap_compat_m389B L).symm,
    shrWrap_valid_m389B h'pv L (fun ρ hρ => .inr (LftSet.mem_filterLe.mp
      (Finset.mem_toList.mp hρ)).1),
    hns', hid_mutBorrow_m389B hD hσw hty ha hse hns'⟩

/-- **G1b-INT at a forgettability outcome** (round m382B's `Env.G1bForgetOpen_m382B`, with the
    forgettability kept at its own index): `τ''_f := shr_loan(Α'' ∖ dead, ⊥ τ_f)`. -/
theorem g1bForget_m389B {Δ : TyVarCtx} {Γ : LftCtx} {ΑC Α'' : LftSet} {β : Option Lifetime}
    {τf : Ty} {π : List HStep_m61D} {a : Lifetime}
    (hfw : τf.WellFormed D Δ) (ha : ¬ LftDead Γ (some a)) (hβ : LftDead Γ β) (hfg : Forgettable D Δ Γ Α'' false τf) :
    ∃ τf'', Subtype D Δ Γ ΑC τf τf'' ∧ Forgettable D Δ Γ Α'' false τf'' ∧
      τf''.WellFormed D Δ ∧ Compat D τf τf'' ∧ τf''.ValidLifetimes Γ ∧
      ¬ Sees_m61D D Γ (.mutLoan (LftVar.ofOpt β) τf'') π (some a) ∧
      HidAt_m61D D Γ (.mutLoan (LftVar.ofOpt β) τf'') π := by
  set L := liveList_m389B Γ Α''
  refine ⟨shrWrap_m389B L (.bot τf),
    shrWrap_right_m389B L (SubtypeM.bot rfl
      (hfg.change_alpha (retarget_liveList_m389B Finset.subset_union_right)) .refl
      (fun h => by cases h)),
    shrWrap_forget_m389B (fun _ => .bot rfl) L
      (fun ρ hρ => ⟨ρ, (mem_liveList_m389B.mp hρ).1, LftLe.refl⟩),
    shrWrap_wf_m389B (Ty.WellFormed.bot_iff.mpr hfw) L,
    (Compat.bot rfl .refl).symm.trans (shrWrap_compat_m389B L).symm,
    shrWrap_valid_m389B (Ty.ValidLifetimes_bot.mpr trivial) L
      (fun ρ hρ => LftValid.of_not_dead_m389B (mem_liveList_m389B.mp hρ).2),
    fun h => ?_, .mutLoanL rfl (shrWrap_hid_m389B .bot L)⟩
  obtain ⟨Γe, τe, hw, hd⟩ := sees_mutLoan_dead_m389B hβ (sees_mutLoan_shrWrap_m389B h)
  cases hw with
  | nil => exact ha hd

/-- **G1b-INT at Subtype-ReservedLoan-Left, congruence roots** (round m382B's
    `Env.G1bLeftOpen_m382B` for a continuation `mut_loan β τ_f ≤ t` whose root is Subtype-Refl,
    Subtype-MutableLoan or Subtype-MutableLoan-Dead-Left; every other root is rerouted to the
    node by the dispatch): `τ''_f := τ_f`, `shr_loan(Αn ∖ dead, t')` or `shr_loan(Αn ∖ dead, t)`. -/
theorem g1bLeftL_m389B (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} {ΑC Αn : LftSet}
    {β : Option Lifetime} {τf σw t : Ty} {π : List HStep_m61D} {a : Lifetime}
    (hσw : σw.WellFormed D Δ) (hfw : τf.WellFormed D Δ) (htw : t.WellFormed D Δ)
    (htv : t.ValidLifetimes Γ)
    (hty : Subtype D Δ Γ ΑC σw (.mutLoan (LftVar.ofOpt β) τf))
    (hroot : t = .mutLoan (LftVar.ofOpt β) τf ∨
      (∃ (β' : Option Lifetime) (t' : Ty), t = .mutLoan (LftVar.ofOpt β') t' ∧ LftLe Γ β β' ∧
        SubtypeTF D Δ Γ Αn τf t') ∨
      (LftDead Γ β ∧ SubtypeTF D Δ Γ Αn τf t))
    (hse : Sees_m61D D Γ σw π (some a)) (hns : ¬ Sees_m61D D Γ t π (some a)) :
    ∃ τf'', Subtype D Δ Γ ΑC τf τf'' ∧
      SubtypeTF D Δ Γ Αn (.mutLoan (LftVar.ofOpt β) τf'') t ∧
      τf''.WellFormed D Δ ∧ Compat D τf τf'' ∧ τf''.ValidLifetimes Γ ∧
      ¬ Sees_m61D D Γ (.mutLoan (LftVar.ofOpt β) τf'') π (some a) ∧
      HidAt_m61D D Γ (.mutLoan (LftVar.ofOpt β) τf'') π := by
  set L := liveList_m389B Γ Αn
  have hwrap : ∀ {Y : Ty}, SubtypeTF D Δ Γ Αn τf Y → Subtype D Δ Γ ΑC τf (shrWrap_m389B L Y) :=
    fun hY => shrWrap_right_m389B L (Subtype.retarget_alpha hY.toSubtype
      (retarget_liveList_m389B Finset.subset_union_right))
  have hsub : ∀ {Y : Ty}, SubtypeTF D Δ Γ Αn (shrWrap_m389B L Y) Y :=
    shrWrap_subsumed_m389B (.refl rfl) L (fun ρ hρ => (mem_liveList_m389B.mp hρ).1)
  have hvL : ∀ ρ ∈ L, LftValid Γ ρ :=
    fun ρ hρ => LftValid.of_not_dead_m389B (mem_liveList_m389B.mp hρ).2
  rcases hroot with ht | ⟨β', t', ht, hββ, hf'⟩ | ⟨hβd, hf'⟩
  · subst ht
    exact ⟨τf, .refl, .refl rfl, hfw, .refl, (Ty.ValidLifetimes_mutLoan.mp htv).2, hns,
      hid_mutLoan_m389B hD hσw (Ctx.Le.refl Γ) hty .refl hse hns⟩
  · subst ht
    have hns' : ¬ Sees_m61D D Γ (.mutLoan (LftVar.ofOpt β) (shrWrap_m389B L t')) π (some a) :=
      fun h => hns (sees_mutLoan_le_m389B hββ (sees_mutLoan_shrWrap_m389B h))
    exact ⟨shrWrap_m389B L t', hwrap hf',
      .mutLoan (α := β) (β := β') (by rw [LftVar.monadLift_eq_ofOpt])
        (by rw [LftVar.monadLift_eq_ofOpt]) hββ hsub,
      shrWrap_wf_m389B (Ty.WellFormed.mutLoan_iff.mp htw).1 L,
      (Subtype.toCompat hD hf'.toSubtype hfw).trans (shrWrap_compat_m389B L).symm,
      shrWrap_valid_m389B (Ty.ValidLifetimes_mutLoan.mp htv).2 L hvL, hns',
      hid_mutLoan_m389B hD hσw (Ctx.Le.refl Γ) hty (hwrap hf') hse hns'⟩
  · have hns' : ¬ Sees_m61D D Γ (.mutLoan (LftVar.ofOpt β) (shrWrap_m389B L t)) π (some a) :=
      fun h => hns (sees_mutLoan_dead_m389B hβd (sees_mutLoan_shrWrap_m389B h))
    exact ⟨shrWrap_m389B L t, hwrap hf',
      .mutLoanDeadLeft (α := β) (by rw [LftVar.monadLift_eq_ofOpt]) rfl hβd hsub,
      shrWrap_wf_m389B htw L,
      (Subtype.toCompat hD hf'.toSubtype hfw).trans (shrWrap_compat_m389B L).symm,
      shrWrap_valid_m389B htv L hvL, hns',
      hid_mutLoan_m389B hD hσw (Ctx.Le.refl Γ) hty (hwrap hf') hse hns'⟩

/-- **G1b-INT's ARB twin at Subtype-ReservedBorrow-Left, congruence roots** (round m382B's
    `Env.G1bLeftBOpen_m382B` — FALSE as stated at a Subtype-Bot root, see `bc3-wB-m389.md` — for a
    continuation `&β mut (τ_f | τ_p) ≤ t` whose root is Subtype-Refl or Subtype-MutableBorrow; every
    other root is rerouted to the node by the dispatch): `τ''_p := τ_p` or
    `shr_loan(filterLe β Αn, τ'_c)`. -/
theorem g1bLeftB_m389B (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} {ΑC Αn : LftSet}
    {β : Option Lifetime} {τf τp σw t : Ty} {π : List HStep_m61D} {a : Lifetime}
    (hσw : σw.WellFormed D Δ) (hpw : τp.WellFormed D Δ) (htw : t.WellFormed D Δ)
    (htv : t.ValidLifetimes Γ)
    (hty : Subtype D Δ Γ ΑC σw (.mutBorrow (LftVar.ofOpt β) τf τp))
    (hroot : t = .mutBorrow (LftVar.ofOpt β) τf τp ∨
      ∃ (β' : Option Lifetime) (τ'f τ'c : Ty), t = .mutBorrow (LftVar.ofOpt β') τ'f τ'c ∧
        LftGe Γ β β' ∧ SubtypeTF D Δ Γ ∅ τ'f τf ∧
        SubtypeTF D Δ Γ (LftSet.filterLe Γ β Αn) τp τ'c ∧ τ'f.WellFormed D Δ)
    (hse : Sees_m61D D Γ σw π (some a)) (hns : ¬ Sees_m61D D Γ t π (some a)) :
    ∃ τp'', Subtype D Δ Γ (LftSet.filterLe Γ β ΑC) τp τp'' ∧
      SubtypeTF D Δ Γ Αn (.mutBorrow (LftVar.ofOpt β) τf τp'') t ∧
      τp''.WellFormed D Δ ∧ Compat D τp τp'' ∧ τp''.ValidLifetimes Γ ∧
      ¬ Sees_m61D D Γ (.mutBorrow (LftVar.ofOpt β) τf τp'') π (some a) ∧
      HidAt_m61D D Γ (.mutBorrow (LftVar.ofOpt β) τf τp'') π := by
  rcases hroot with ht | ⟨β', τ'f, τ'c, ht, hββ, hpf, hpc, hw'f⟩
  · subst ht
    exact ⟨τp, .refl, .refl rfl, hpw, .refl, (Ty.ValidLifetimes_mutBorrow.mp htv).2.2, hns,
      hid_mutBorrow_m389B hD hσw hty .refl hse hns⟩
  · subst ht
    set L := (LftSet.filterLe Γ β Αn).toList
    have ha : Subtype D Δ Γ (LftSet.filterLe Γ β ΑC) τp (shrWrap_m389B L τ'c) :=
      shrWrap_right_m389B L (Subtype.mono_alpha hpc.toSubtype
        (fun x hx => Finset.mem_union_right _ (by simpa [L] using hx)))
    have hns' : ¬ Sees_m61D D Γ (.mutBorrow (LftVar.ofOpt β) τf (shrWrap_m389B L τ'c)) π
        (some a) :=
      fun h => hns (sees_mutBorrow_shrWrap_m389B h)
    exact ⟨shrWrap_m389B L τ'c, ha,
      .mutBorrow (α := β) (β := β') (by rw [LftVar.monadLift_eq_ofOpt])
        (by rw [LftVar.monadLift_eq_ofOpt]) hββ hpf
        (shrWrap_subsumed_m389B (.refl rfl) L (fun ρ hρ => Finset.mem_toList.mp hρ)) hw'f,
      shrWrap_wf_m389B (Ty.WellFormed.mutBorrow_iff.mp htw).2.2.1 L,
      (Subtype.toCompat hD hpc.toSubtype hpw).trans (shrWrap_compat_m389B L).symm,
      shrWrap_valid_m389B (Ty.ValidLifetimes_mutBorrow.mp htv).2.2 L
        (fun ρ hρ => .inr (LftSet.mem_filterLe.mp (Finset.mem_toList.mp hρ)).1),
      hns', hid_mutBorrow_m389B hD hσw hty ha hse hns'⟩

end BorrowCheck.BC

end


