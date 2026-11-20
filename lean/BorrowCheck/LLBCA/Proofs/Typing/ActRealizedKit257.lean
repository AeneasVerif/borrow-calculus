module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOrder97
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlShiftKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.KitE2Call
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ShrWrap
public import BorrowCheck.LLBCA.Proofs.Expand
public import BorrowCheck.LLBCA.Proofs.Typing.ActRealizedDefs269
public import BorrowCheck.LLBCA.Proofs.Typing.SpineView275
public import BorrowCheck.LLBCA.Proofs.ExpandGraph
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed

/-!
# The activated-node fact `act_realized`: the kit (round m260A, K1)

`reports/bc3-wA-m260.md`; design `reports/bc3-wI-m257.md` (investigator m257I). Additive: nothing here
changes `Env.SimInvariant` or any existing statement.

* `RWalk_m257I`, `TyRef_m257I` / `TyRef0_m257I`: structural walks of a BC type and "keeps the kills".
* `Value.ArlOk_m257I` / `Value.ArbOk_m257I`, `Value.ActRealized_m257I` (context form, carried by an
  End phase) and `Value.ActRealized0_m257I` / `Env.ActRealized0_m257I` (the stored, context-free form).
* Preservation: creation by `resBorrowActivate` / `resBorrowCyclic`, every `DirectReorgEnd` rule (per
  node, and the generic write lemma), `mutBorrowKill` and `resBorrowActivate` at environment level,
  the closing `Value.EndLifetimes` (both forms), lifetime renaming (collapse included), switch
  expansion (types and `Value.expandFn`), ARL-LIFT (fold level included), the `⊥`-wrap of a child.

Ported from the scratch files `Tests/M257I{Kills,Final,Transport,End,Frame,More}Scratch.lean`.
The definitions of the stored form (`RWalk_m257I`, `TyRef0_m257I`, `Value.ArlOk0_m257I`, …,
`Env.ActRealized0_m257I`) are in `Typing/ActRealizedDefs269.lean` (moved unchanged, round m269A).
-/

@[expose] public section

/-! Ported from the scratch file `M257IKillsScratch.lean` (investigator m257I). -/
/-! Scratch (investigator m257I, `reports/bc3-wI-m257.md`): the FINAL form of the activated-node
    fact, context-free.

    `RWalk_m257I τ π K`: a structural walk of the BC type `τ` along the type path `π`, passing the
    type-level loan layers of lifetimes `K` (no context, no fold step, no side condition).
    `TyRef_m257I Γ τ τ'`: `τ'` keeps the kills of `τ` — every walk of `τ` is a walk of `τ'` whose
    loan layers contain every lifetime of the first that is not dead in `Γ`. A preorder, monotone
    in the dead set of `Γ`.
    `Value.ArlOk_m257I`: the fact at an activated reserved loan. -/

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- `K'` keeps the kills of `K` in `Γ`. -/
def KillsLe_m257I (Γ : BC.LftCtx) (K K' : List (Option Lifetime)) : Prop :=
  ∀ a ∈ K, BC.LftDead Γ a ∨ a ∈ K'

theorem KillsLe_m257I.refl (Γ : BC.LftCtx) (K : List (Option Lifetime)) : KillsLe_m257I Γ K K :=
  fun _ h => .inr h

theorem KillsLe_m257I.trans {Γ : BC.LftCtx} {K K' K'' : List (Option Lifetime)}
    (h : KillsLe_m257I Γ K K') (h' : KillsLe_m257I Γ K' K'') : KillsLe_m257I Γ K K'' := by
  intro a ha
  rcases h a ha with hd | hm
  · exact .inl hd
  · exact h' a hm

theorem KillsLe_m257I.mono {Γ Γ' : BC.LftCtx} {K K' : List (Option Lifetime)}
    (hΓ : ∀ a, BC.LftDead Γ a → BC.LftDead Γ' a) (h : KillsLe_m257I Γ K K') :
    KillsLe_m257I Γ' K K' := by
  intro a ha
  rcases h a ha with hd | hm
  · exact .inl (hΓ a hd)
  · exact .inr hm

theorem KillsLe_m257I.cons {Γ : BC.LftCtx} {K K' : List (Option Lifetime)} {a : Option Lifetime}
    (h : KillsLe_m257I Γ K K') : KillsLe_m257I Γ (a :: K) (a :: K') := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inr (List.mem_cons_self ..)
  · rcases h x hx with hd | hm
    · exact .inl hd
    · exact .inr (List.mem_cons_of_mem _ hm)

/-- **`τ'` keeps the kills of `τ`** (in `Γ`): every structural walk of `τ` is a walk of `τ'` along
    the same path whose loan layers contain every lifetime of the first that is not dead in `Γ`. -/
def TyRef_m257I (Γ : BC.LftCtx) (τ τ' : BC.Ty) : Prop :=
  ∀ (π : List RStep_m257I) (K : List (Option Lifetime)), RWalk_m257I τ π K →
    ∃ K', RWalk_m257I τ' π K' ∧ KillsLe_m257I Γ K K'

theorem TyRef_m257I.refl (Γ : BC.LftCtx) (τ : BC.Ty) : TyRef_m257I Γ τ τ :=
  fun _ K h => ⟨K, h, KillsLe_m257I.refl Γ K⟩

theorem TyRef_m257I.of_eq {Γ : BC.LftCtx} {τ τ' : BC.Ty} (h : τ = τ') : TyRef_m257I Γ τ τ' :=
  h ▸ TyRef_m257I.refl Γ τ

theorem TyRef_m257I.trans {Γ : BC.LftCtx} {τ τ' τ'' : BC.Ty} (h : TyRef_m257I Γ τ τ')
    (h' : TyRef_m257I Γ τ' τ'') : TyRef_m257I Γ τ τ'' := by
  intro π K hw
  obtain ⟨K', hw', hk⟩ := h π K hw
  obtain ⟨K'', hw'', hk'⟩ := h' π K' hw'
  exact ⟨K'', hw'', hk.trans hk'⟩

/-- Monotone in the dead set: an End phase, a weakening. -/
theorem TyRef_m257I.mono {Γ Γ' : BC.LftCtx} {τ τ' : BC.Ty}
    (hΓ : ∀ a, BC.LftDead Γ a → BC.LftDead Γ' a) (h : TyRef_m257I Γ τ τ') :
    TyRef_m257I Γ' τ τ' := by
  intro π K hw
  obtain ⟨K', hw', hk⟩ := h π K hw
  exact ⟨K', hw', hk.mono hΓ⟩

/-! ## Congruences and the layer lemmas -/

theorem TyRef_m257I.box {Γ : BC.LftCtx} {τ τ' : BC.Ty} (h : TyRef_m257I Γ τ τ') :
    TyRef_m257I Γ (.box τ) (.box τ') := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | box hw =>
      obtain ⟨K', hw', hk⟩ := h _ _ hw
      exact ⟨K', .box hw', hk⟩

theorem TyRef_m257I.mutBorrow {Γ : BC.LftCtx} {α α' : Option BC.LftVar} {p p' c c' : BC.Ty}
    (h : TyRef_m257I Γ c c') : TyRef_m257I Γ (.mutBorrow α p c) (.mutBorrow α' p' c') := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | mutBorrow hw =>
      obtain ⟨K', hw', hk⟩ := h _ _ hw
      exact ⟨K', .mutBorrow hw', hk⟩

/-- A loan layer whose lifetime is kept, or erased when dead. -/
theorem TyRef_m257I.mutLoan {Γ : BC.LftCtx} {a a' : Option Lifetime} {τ τ' : BC.Ty}
    (ha : a = a' ∨ BC.LftDead Γ a) (h : TyRef_m257I Γ τ τ') :
    TyRef_m257I Γ (.mutLoan (BC.LftVar.ofOpt a) τ) (.mutLoan (BC.LftVar.ofOpt a') τ') := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | mutLoan he hw =>
      obtain rfl := BC.LftVar.ofOpt_inj.mp he
      obtain ⟨K', hw', hk⟩ := h _ _ hw
      refine ⟨a' :: K', .mutLoan rfl hw', ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases ha with rfl | hd
        · exact .inr (List.mem_cons_self ..)
        · exact .inl hd
      · rcases hk x hx with hd | hm
        · exact .inl hd
        · exact .inr (List.mem_cons_of_mem _ hm)

/-- One more loan layer on the right (the stored re-check type of a HIDDEN loan). -/
theorem TyRef_m257I.addLayer {Γ : BC.LftCtx} {b : Option Lifetime} {τ τ' : BC.Ty}
    (h : TyRef_m257I Γ τ τ') : TyRef_m257I Γ τ (.mutLoan (BC.LftVar.ofOpt b) τ') := by
  intro π K hw
  obtain ⟨K', hw', hk⟩ := h _ _ hw
  exact ⟨b :: K', .mutLoan rfl hw', fun x hx => (hk x hx).imp id (List.mem_cons_of_mem _)⟩

/-- A loan layer of a dead lifetime on the left is transparent. -/
theorem TyRef_m257I.dropDeadLayer {Γ : BC.LftCtx} {b : Option Lifetime} {τ τ' : BC.Ty}
    (hb : BC.LftDead Γ b) (h : TyRef_m257I Γ τ τ') :
    TyRef_m257I Γ (.mutLoan (BC.LftVar.ofOpt b) τ) τ' := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | mutLoan he hw =>
      obtain rfl := BC.LftVar.ofOpt_inj.mp he
      obtain ⟨K', hw', hk⟩ := h _ _ hw
      refine ⟨K', hw', ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl hb
      · exact hk x hx

/-- The view of an activated reserved loan from its re-check type. -/
theorem RWalk_m257I.resLoan_of_mutLoan {α β : Option BC.LftVar} {p c f : BC.Ty}
    {π : List RStep_m257I} {K : List (Option Lifetime)} (h : RWalk_m257I (.mutLoan β f) π K) :
    RWalk_m257I (.resLoan α p c β f) π K := by
  cases h with
  | nil => exact .nil
  | mutLoan he hw => exact .resFut he hw

theorem TyRef_m257I.resLoan_of_mutLoan (Γ : BC.LftCtx) (α β : Option BC.LftVar) (p c f : BC.Ty) :
    TyRef_m257I Γ (.mutLoan β f) (.resLoan α p c β f) :=
  fun _ K h => ⟨K, h.resLoan_of_mutLoan, KillsLe_m257I.refl Γ K⟩

/-- The view of an activated reserved borrow from its re-check type. -/
theorem RWalk_m257I.resBorrow_of_mutBorrow {α β : Option BC.LftVar} {p f : BC.Ty}
    {π : List RStep_m257I} {K : List (Option Lifetime)}
    (h : RWalk_m257I (.mutBorrow β f p) π K) : RWalk_m257I (.resBorrow α p β f) π K := by
  cases h with
  | nil => exact .nil
  | mutBorrow hw => exact .resBorrow hw

/-! ## The lifetimes a walk passes are lifetimes of the type -/

theorem RWalk_m257I.mem_lifetimes {τ : BC.Ty} {π : List RStep_m257I}
    {K : List (Option Lifetime)} (h : RWalk_m257I τ π K) {ℓ : Lifetime} (hℓ : some ℓ ∈ K) :
    ℓ ∈ τ.lifetimes := by
  induction h with
  | nil => simp at hℓ
  | box _ ih => simpa [BC.Ty.lifetimes] using ih hℓ
  | mutBorrow _ ih =>
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr (ih hℓ)
  | resBorrow _ ih =>
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inl (.inl (.inr (ih hℓ)))
  | tuple hk _ ih =>
      simp only [BC.Ty.lifetimes]
      exact BC.Tys.mem_foldl_lifetimes (List.mem_of_getElem? hk) (ih hℓ)
  | cons hk _ ih =>
      simp only [BC.Ty.lifetimes]
      exact BC.Tys.mem_foldl_lifetimes (List.mem_of_getElem? hk) (ih hℓ)
  | @ite s b τ₀ τ₁ π K _ ih =>
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      cases b with
      | true => exact .inl (ih hℓ)
      | false => exact .inr (ih hℓ)
  | @mutLoan α a τ π K hα _ ih =>
      subst hα
      rcases List.mem_cons.mp hℓ with he | hm
      · subst he
        simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?]
      · simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr (ih hm)
  | shrLoan _ ih =>
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr (ih hℓ)
  | @resFut α β b τp τc τf π K hβ _ ih =>
      subst hβ
      rcases List.mem_cons.mp hℓ with he | hm
      · subst he
        simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?]
      · simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr (ih hm)
  | resCur _ ih =>
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inl (.inl (.inr (ih hℓ)))

/-! ## The activated-node fact -/

/-- **The fact at an activated reserved loan `ARL(α, τ_p, τ_c, β, τ_f, w)`** (final form):
    the re-check type `mut_loan β τ_f` keeps the kills of the child's view; or the child is a live
    reservation / an activated reserved loan and the re-check type keeps the kills of its loan
    view (then the content of a live reservation child is NOT covered: class (R-c′)). Round m275B:
    the child's SPINE view (`Value.spineView_m275B`), as the stored form. -/
def Value.ArlOk_m257I (Γ : BC.LftCtx) (β : Option Lifetime) (τ_f : BC.Ty) (w : Value) : Prop :=
  TyRef_m257I Γ w.spineView_m275B (.mutLoan (BC.LftVar.ofOpt β) τ_f) ∨
    (w.IsResNode_m257I ∧ TyRef_m257I Γ w.loanView_m257I (.mutLoan (BC.LftVar.ofOpt β) τ_f))

/-- The fact at an activated reserved borrow `ARB(α, τ_p, β, τ_f, w)` (the child's spine view,
    round m275B). -/
def Value.ArbOk_m257I (Γ : BC.LftCtx) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (w : Value) : Prop :=
  TyRef_m257I Γ w.spineView_m275B (.mutBorrow (BC.LftVar.ofOpt β) τ_f τ_p)

/-- A fact on the BC view of a value is a fact on its spine view (round m275B). -/
theorem TyRef_m257I.spineView_of_toBC_m275B {Γ : BC.LftCtx} {w : Value} {τ : BC.Ty}
    (h : TyRef_m257I Γ w.toBC τ) : TyRef_m257I Γ w.spineView_m275B τ :=
  fun π K hw => h π K (RWalk_m257I.toBC_of_spineView_m275B w hw)

/-- A cut keeps no kill (round m275B). -/
theorem TyRef_m257I.cut_m275B (Γ : BC.LftCtx) (τ : BC.Ty) : TyRef_m257I Γ cutTy_m275B τ := by
  intro π K hw
  obtain ⟨rfl, rfl⟩ := RWalk_m257I.bot_m275B hw
  exact ⟨[], .nil, fun _ h => by simp at h⟩

/-- **`act_realized` on a value** (final form). -/
def Value.ActRealized_m257I (Γ : BC.LftCtx) (v : Value) : Prop :=
  (∀ (Q : PathElems) (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (c : Value), Read v Q (.activatedResLoan α τ_p τ_c β τ_f c) →
      c.ArlOk_m257I Γ β τ_f) ∧
  (∀ (Q : PathElems) (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (c : Value), Read v Q (.activatedResBorrow α τ_p β τ_f c) →
      c.ArbOk_m257I Γ τ_p β τ_f)

/-- **The candidate stored conjunct `act_realized(Γ, Ω)`** (final form): every binding, in
    `Γ^Ω`. -/
def Env.ActRealized_m257I (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (b : BC.Binder) (root : Value), (b, root) ∈ Ω.bindings →
    root.ActRealized_m257I (Env.hctx Γ Ω)

theorem Value.ArlOk_m257I.mono {Γ Γ' : BC.LftCtx} {β : Option Lifetime} {τ_f : BC.Ty} {w : Value}
    (hΓ : ∀ a, BC.LftDead Γ a → BC.LftDead Γ' a) (h : w.ArlOk_m257I Γ β τ_f) :
    w.ArlOk_m257I Γ' β τ_f := by
  rcases h with h | ⟨hr, h⟩
  · exact .inl (h.mono hΓ)
  · exact .inr ⟨hr, h.mono hΓ⟩

theorem Value.ActRealized_m257I.mono {Γ Γ' : BC.LftCtx} {v : Value}
    (hΓ : ∀ a, BC.LftDead Γ a → BC.LftDead Γ' a) (h : v.ActRealized_m257I Γ) :
    v.ActRealized_m257I Γ' :=
  ⟨fun Q α τ_p τ_c β τ_f c hr => (h.1 Q α τ_p τ_c β τ_f c hr).mono hΓ,
    fun Q α τ_p β τ_f c hr => (h.2 Q α τ_p β τ_f c hr).mono hΓ⟩

/-- The loan view of a value is kept by its full view. -/
theorem Value.tyRef_loanView_toBC_m257I (Γ : BC.LftCtx) (w : Value) :
    TyRef_m257I Γ w.loanView_m257I w.toBC := by
  cases w with
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      cases res with
      | true =>
          simp only [Value.loanView_m257I, Value.toBC]
          rw [BC.LftVar.monadLift_eq_ofOpt β]
          exact TyRef_m257I.resLoan_of_mutLoan Γ _ _ _ _ _
      | false => exact TyRef_m257I.refl Γ _
  | activatedResLoan α τ_p τ_c β τ_f v =>
      simp only [Value.loanView_m257I, Value.toBC]
      rw [BC.LftVar.monadLift_eq_ofOpt β]
      exact TyRef_m257I.resLoan_of_mutLoan Γ _ _ _ _ _
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact TyRef_m257I.refl Γ _

/-- Exact content (what the realized retarget G1 gives). -/
theorem Value.ArlOk_m257I.of_eq {Γ : BC.LftCtx} {β : Option Lifetime} {τ_f : BC.Ty} {w : Value}
    (h : w.toBC = .mutLoan (BC.LftVar.ofOpt β) τ_f) : w.ArlOk_m257I Γ β τ_f :=
  .inl (TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq h))

/-- Creation at a HIDDEN loan (`resBorrowActivate`, `vis = false`): the child's view is the bare
    future type. -/
theorem Value.ArlOk_m257I.of_hidden {Γ : BC.LftCtx} {β : Option Lifetime} {τ_f : BC.Ty}
    {w : Value} (h : w.toBC = τ_f) : w.ArlOk_m257I Γ β τ_f :=
  .inl (TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.addLayer (TyRef_m257I.of_eq h)))

/-- A lifted node (ARL-LIFT, `Subtype.arlLift_leaf_m140D`): the node stores the reservation's own
    future. -/
theorem Value.ArlOk_m257I.lift {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value} {vis : Bool} {τs : List BC.Ty} :
    (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).ArlOk_m257I Γ β (latestFuture τ_f τs) :=
  .inr ⟨trivial, TyRef_m257I.refl Γ _⟩

/-- What a rewrite of the child owes: its new view (and loan view) keeps no more kills than the
    old one. -/
theorem Value.ArlOk_m257I.of_pull {Γ : BC.LftCtx} {β : Option Lifetime} {τ_f : BC.Ty}
    {w w' : Value} (h : w.ArlOk_m257I Γ β τ_f)
    (hv : TyRef_m257I Γ w'.spineView_m275B w.spineView_m275B)
    (hl : w.IsResNode_m257I → w'.IsResNode_m257I ∧ TyRef_m257I Γ w'.loanView_m257I w.loanView_m257I) :
    w'.ArlOk_m257I Γ β τ_f := by
  rcases h with h | ⟨hr, h⟩
  · exact .inl (hv.trans h)
  · exact .inr ⟨(hl hr).1, (hl hr).2.trans h⟩

end BorrowCheck.LLBCA

/-! Ported from the scratch file `M257IFinalScratch.lean` (investigator m257I). -/
/-! Scratch (investigator m257I, `reports/bc3-wI-m257.md`): the STORED form of `act_realized` is
    context-free.

    `TyRef0_m257I τ τ'`: `TyRef_m257I` with "dead in `Γ`" read as "is `∅`". It implies
    `TyRef_m257I Γ` in every `Γ`, and is implied by it when no lifetime of `τ` is dead in `Γ` — the
    situation of every state of the invariant (`Env.AllValidLifetimes`). The `Γ` form is the one
    an End phase carries between its rules. -/

namespace BorrowCheck.LLBCA
open BorrowCheck

theorem TyRef0_m257I.toCtx {τ τ' : BC.Ty} (h : TyRef0_m257I τ τ') (Γ : BC.LftCtx) :
    TyRef_m257I Γ τ τ' := by
  intro π K hw
  obtain ⟨K', hw', hk⟩ := h π K hw
  refine ⟨K', hw', fun a ha => ?_⟩
  rcases hk a ha with rfl | hm
  · exact .inl (.emptyDead rfl)
  · exact .inr hm

theorem TyRef_m257I.to0 {Γ : BC.LftCtx} {τ τ' : BC.Ty} (h : TyRef_m257I Γ τ τ')
    (hlive : ∀ ℓ ∈ τ.lifetimes, ¬ BC.LftDead Γ (some ℓ)) : TyRef0_m257I τ τ' := by
  intro π K hw
  obtain ⟨K', hw', hk⟩ := h π K hw
  refine ⟨K', hw', fun a ha => ?_⟩
  rcases hk a ha with hd | hm
  · cases a with
    | none => exact .inl rfl
    | some ℓ => exact (hlive ℓ (hw.mem_lifetimes ha) hd).elim
  · exact .inr hm

/-- Stored form ⟹ the form an End phase carries, in every context. -/
theorem Value.ActRealized0_m257I.toCtx {v : Value} (h : v.ActRealized0_m257I) (Γ : BC.LftCtx) :
    v.ActRealized_m257I Γ := by
  refine ⟨fun Q α τ_p τ_c β τ_f c hr => ?_, fun Q α τ_p β τ_f c hr => (h.2 Q α τ_p β τ_f c hr).toCtx Γ⟩
  rcases h.1 Q α τ_p τ_c β τ_f c hr with h | ⟨hres, h⟩
  · exact .inl (h.toCtx Γ)
  · exact .inr ⟨hres, h.toCtx Γ⟩

theorem Env.ActRealized0_m257I.toCtx {Ω : Env} (h : Env.ActRealized0_m257I Ω) (Γ : BC.LftCtx) :
    Env.ActRealized_m257I Γ Ω := fun b root hb => (h b root hb).toCtx _

/-- The carried form ⟹ the stored form, when no lifetime of the view (or loan view) of the child
    of an activated node is dead in `Γ` (every state of the invariant: `Env.AllValidLifetimes`). -/
theorem Value.ActRealized_m257I.to0 {Γ : BC.LftCtx} {v : Value} (h : v.ActRealized_m257I Γ)
    (hl : ∀ (Q : PathElems) (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (c : Value), Read v Q (.activatedResLoan α τ_p τ_c β τ_f c) →
      ∀ ℓ, ℓ ∈ c.spineView_m275B.lifetimes ∨ ℓ ∈ c.loanView_m257I.lifetimes →
        ¬ BC.LftDead Γ (some ℓ))
    (hb : ∀ (Q : PathElems) (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (c : Value), Read v Q (.activatedResBorrow α τ_p β τ_f c) →
      ∀ ℓ ∈ c.spineView_m275B.lifetimes, ¬ BC.LftDead Γ (some ℓ)) :
    v.ActRealized0_m257I := by
  refine ⟨fun Q α τ_p τ_c β τ_f c hr => ?_,
    fun Q α τ_p β τ_f c hr => (h.2 Q α τ_p β τ_f c hr).to0 (hb Q α τ_p β τ_f c hr)⟩
  rcases h.1 Q α τ_p τ_c β τ_f c hr with h' | ⟨hres, h'⟩
  · exact .inl (h'.to0 fun ℓ hℓ => hl Q α τ_p τ_c β τ_f c hr ℓ (.inl hℓ))
  · exact .inr ⟨hres, h'.to0 fun ℓ hℓ => hl Q α τ_p τ_c β τ_f c hr ℓ (.inr hℓ)⟩

/-- A renaming keeps the stored form, with NO hypothesis on `σ` (a collapse included). Type
    level; the walk lemmas are `RWalk_m257I.substLifetimes` / `.of_substLifetimes` of
    `M257ITransportScratch`, restated here as hypotheses to keep this file self-contained. -/
theorem TyRef0_m257I.map {σ : Lifetime → Lifetime} {τ τ' σ_τ σ_τ' : BC.Ty}
    (hto : ∀ {π K}, RWalk_m257I τ' π K → RWalk_m257I σ_τ' π (K.map (Option.map σ)))
    (hof : ∀ {π K'}, RWalk_m257I σ_τ π K' → ∃ K, RWalk_m257I τ π K ∧ K' = K.map (Option.map σ))
    (h : TyRef0_m257I τ τ') : TyRef0_m257I σ_τ σ_τ' := by
  intro π K' hw
  obtain ⟨K, hw₀, rfl⟩ := hof hw
  obtain ⟨K₂, hw₂, hk⟩ := h π K hw₀
  refine ⟨_, hto hw₂, fun a ha => ?_⟩
  obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
  rcases hk a₀ ha₀ with rfl | hm
  · exact .inl rfl
  · exact .inr (List.mem_map.mpr ⟨a₀, hm, rfl⟩)

end BorrowCheck.LLBCA

/-! Ported from the scratch file `M257ITransportScratch.lean` (investigator m257I). -/
/-! Scratch (m257I transports): the rewrites of the child's view and of the stored types IN
    PARALLEL keep `TyRef_m257I` / `Value.ActRealized_m257I`. -/

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ## A1. `BC.Ty.EndLifetimes` -/

/-- The pointwise relation between the kills of a walk of `τ` and of the walk of its ended
    type: equal, or the first is dead in `Ξ` and the second is `∅`. -/
def KEnd_m257I (Ξ : BC.LftCtx) (a a' : Option Lifetime) : Prop :=
  a = a' ∨ (BC.LftDead Ξ a ∧ a' = none)

theorem KEnd_m257I.endLft (Ξ : BC.LftCtx) (a : Option Lifetime) :
    KEnd_m257I Ξ a (Ξ.endLft a) := by
  unfold BC.LftCtx.endLft
  by_cases h : BC.LftDead Ξ a
  · rw [if_pos h]
    exact .inr ⟨h, rfl⟩
  · rw [if_neg h]
    exact .inl rfl

theorem BC.LftVar.ofOpt_eq_none_m257I {a : Option Lifetime}
    (h : (none : Option BC.LftVar) = BC.LftVar.ofOpt a) : a = none := by
  cases a with
  | none => rfl
  | some x => simp [BC.LftVar.ofOpt] at h

/-- A walk of the ended type comes from a walk of the type. -/
theorem _root_.BorrowCheck.BC.Ty.EndLifetimes.rwalk_right_m257I {D : BC.DeclCtx} {Ξ : BC.LftCtx} {τ τ' : BC.Ty}
    (h : BC.Ty.EndLifetimes D Ξ τ τ') {π : List RStep_m257I} {K' : List (Option Lifetime)}
    (hw : RWalk_m257I τ' π K') :
    ∃ K, RWalk_m257I τ π K ∧ List.Forall₂ (KEnd_m257I Ξ) K K' := by
  induction h generalizing π K' with
  | lit hv hv' =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | var hv hv' =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | box hv hv' _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | box hw =>
          obtain ⟨K, hK, hr⟩ := ih hw
          exact ⟨K, .box hK, hr⟩
  | mutBorrowDead hv hv' _ _ _ _ ihc =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | mutBorrow hw =>
          obtain ⟨K, hK, hr⟩ := ihc hw
          exact ⟨K, .mutBorrow hK, hr⟩
  | mutBorrowLive hv hv' _ _ _ _ ihc =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | mutBorrow hw =>
          obtain ⟨K, hK, hr⟩ := ihc hw
          exact ⟨K, .mutBorrow hK, hr⟩
  | shrBorrowDead hv hv' _ _ _ =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | shrBorrowLive hv hv' _ _ _ =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | resBorrow hv hv' _ _ _ _ ihp _ =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | resBorrow hw =>
          obtain ⟨K, hK, hr⟩ := ihp hw
          exact ⟨K, .resBorrow hK, hr⟩
  | @mutLoanDead Γ v v' α τ τ' hv hv' hd _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @mutLoan _ a _ _ K₀ he hw =>
          obtain rfl := BC.LftVar.ofOpt_eq_none_m257I he
          obtain ⟨K, hK, hr⟩ := ih hw
          exact ⟨α :: K, .mutLoan (BC.LftVar.monadLift_eq_ofOpt α) hK, .cons (.inr ⟨hd, rfl⟩) hr⟩
  | @mutLoanLive Γ v v' α τ τ' hv hv' _ _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @mutLoan _ a _ _ K₀ he hw =>
          obtain rfl := BC.LftVar.monadLift_eq_ofOpt_iff.mp he
          obtain ⟨K, hK, hr⟩ := ih hw
          exact ⟨α :: K, .mutLoan (BC.LftVar.monadLift_eq_ofOpt α) hK, .cons (.inl rfl) hr⟩
  | shrLoanDead hv hv' _ _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | shrLoan hw =>
          obtain ⟨K, hK, hr⟩ := ih hw
          exact ⟨K, .shrLoan hK, hr⟩
  | shrLoanLive hv hv' _ _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | shrLoan hw =>
          obtain ⟨K, hK, hr⟩ := ih hw
          exact ⟨K, .shrLoan hK, hr⟩
  | @resLoan Γ v v' τ_p τ'_p τ_c τ'_c τ_f τ'_f α α' β β' hv hv' hα hβ _ _ _ _ ihc ihf =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @resFut _ _ b _ _ _ _ K₀ he hw =>
          obtain rfl := BC.LftVar.monadLift_eq_ofOpt_iff.mp he
          obtain ⟨K, hK, hr⟩ := ihf hw
          exact ⟨β :: K, .resFut (BC.LftVar.monadLift_eq_ofOpt β) hK, .cons (hβ ▸ KEnd_m257I.endLft Γ β) hr⟩
      | resCur hw =>
          obtain ⟨K, hK, hr⟩ := ihc hw
          exact ⟨K, .resCur hK, hr⟩
  | bot hv hv' _ =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | fnPtr hv hv' =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | @tuple Γ v v' τs τs' hv hv' hlen _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @tuple _ k τ _ _ hk hw =>
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          obtain ⟨K, hK, hr⟩ := ih k (hlen ▸ hlt) hw
          exact ⟨K, .tuple (List.getElem?_eq_getElem (hlen ▸ hlt)) hK, hr⟩
  | adt hv hv' =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | @cons Γ v v' T n τs τs' υs υs' hv hv' _ _ hlen _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @cons _ _ _ _ k τ _ _ hk hw =>
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          obtain ⟨K, hK, hr⟩ := ih k (hlen ▸ hlt) hw
          exact ⟨K, .cons (List.getElem?_eq_getElem (hlen ▸ hlt)) hK, hr⟩
  | symbolic hv hv' =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | ifThenElse hv hv' _ _ ih₀ ih₁ =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @ite _ b _ _ _ _ hw =>
          cases b with
          | true =>
              obtain ⟨K, hK, hr⟩ := ih₀ hw
              exact ⟨K, .ite hK, hr⟩
          | false =>
              obtain ⟨K, hK, hr⟩ := ih₁ hw
              exact ⟨K, .ite hK, hr⟩

/-- A walk of the type gives a walk of the ended type. -/
theorem _root_.BorrowCheck.BC.Ty.EndLifetimes.rwalk_left_m257I {D : BC.DeclCtx} {Ξ : BC.LftCtx} {τ τ' : BC.Ty}
    (h : BC.Ty.EndLifetimes D Ξ τ τ') {π : List RStep_m257I} {K : List (Option Lifetime)}
    (hw : RWalk_m257I τ π K) :
    ∃ K', RWalk_m257I τ' π K' ∧ List.Forall₂ (KEnd_m257I Ξ) K K' := by
  induction h generalizing π K with
  | lit hv hv' =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | var hv hv' =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | box hv hv' _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | box hw =>
          obtain ⟨K, hK, hr⟩ := ih hw
          exact ⟨K, .box hK, hr⟩
  | mutBorrowDead hv hv' _ _ _ _ ihc =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | mutBorrow hw =>
          obtain ⟨K, hK, hr⟩ := ihc hw
          exact ⟨K, .mutBorrow hK, hr⟩
  | mutBorrowLive hv hv' _ _ _ _ ihc =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | mutBorrow hw =>
          obtain ⟨K, hK, hr⟩ := ihc hw
          exact ⟨K, .mutBorrow hK, hr⟩
  | shrBorrowDead hv hv' _ _ _ =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | shrBorrowLive hv hv' _ _ _ =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | resBorrow hv hv' _ _ _ _ ihp _ =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | resBorrow hw =>
          obtain ⟨K, hK, hr⟩ := ihp hw
          exact ⟨K, .resBorrow hK, hr⟩
  | @mutLoanDead Γ v v' α τ τ' hv hv' hd _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @mutLoan _ a _ _ K₀ he hw =>
          obtain rfl := BC.LftVar.monadLift_eq_ofOpt_iff.mp he
          obtain ⟨K, hK, hr⟩ := ih hw
          exact ⟨none :: K, .mutLoan rfl hK, .cons (.inr ⟨hd, rfl⟩) hr⟩
  | @mutLoanLive Γ v v' α τ τ' hv hv' _ _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @mutLoan _ a _ _ K₀ he hw =>
          obtain rfl := BC.LftVar.monadLift_eq_ofOpt_iff.mp he
          obtain ⟨K, hK, hr⟩ := ih hw
          exact ⟨α :: K, .mutLoan (BC.LftVar.monadLift_eq_ofOpt α) hK, .cons (.inl rfl) hr⟩
  | shrLoanDead hv hv' _ _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | shrLoan hw =>
          obtain ⟨K, hK, hr⟩ := ih hw
          exact ⟨K, .shrLoan hK, hr⟩
  | shrLoanLive hv hv' _ _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | shrLoan hw =>
          obtain ⟨K, hK, hr⟩ := ih hw
          exact ⟨K, .shrLoan hK, hr⟩
  | @resLoan Γ v v' τ_p τ'_p τ_c τ'_c τ_f τ'_f α α' β β' hv hv' hα hβ _ _ _ _ ihc ihf =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @resFut _ _ b _ _ _ _ K₀ he hw =>
          obtain rfl := BC.LftVar.monadLift_eq_ofOpt_iff.mp he
          obtain ⟨K, hK, hr⟩ := ihf hw
          exact ⟨β' :: K, .resFut (BC.LftVar.monadLift_eq_ofOpt β') hK, .cons (hβ ▸ KEnd_m257I.endLft Γ β) hr⟩
      | resCur hw =>
          obtain ⟨K, hK, hr⟩ := ihc hw
          exact ⟨K, .resCur hK, hr⟩
  | bot hv hv' _ =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | fnPtr hv hv' =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | @tuple Γ v v' τs τs' hv hv' hlen _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @tuple _ k τ _ _ hk hw =>
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          obtain ⟨K, hK, hr⟩ := ih k hlt hw
          exact ⟨K, .tuple (List.getElem?_eq_getElem (hlen ▸ hlt)) hK, hr⟩
  | adt hv hv' =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | @cons Γ v v' T n τs τs' υs υs' hv hv' _ _ hlen _ ih =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @cons _ _ _ _ k τ _ _ hk hw =>
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          obtain ⟨K, hK, hr⟩ := ih k hlt hw
          exact ⟨K, .cons (List.getElem?_eq_getElem (hlen ▸ hlt)) hK, hr⟩
  | symbolic hv hv' =>
      subst hv hv'
      cases hw
      exact ⟨[], .nil, .nil⟩
  | ifThenElse hv hv' _ _ ih₀ ih₁ =>
      subst hv hv'
      cases hw with
      | nil => exact ⟨[], .nil, .nil⟩
      | @ite _ b _ _ _ _ hw =>
          cases b with
          | true =>
              obtain ⟨K, hK, hr⟩ := ih₀ hw
              exact ⟨K, .ite hK, hr⟩
          | false =>
              obtain ⟨K, hK, hr⟩ := ih₁ hw
              exact ⟨K, .ite hK, hr⟩

theorem KillsLe_m257I.of_kEnd {Ξ Γ : BC.LftCtx} (hΓ : ∀ a, BC.LftDead Ξ a → BC.LftDead Γ a)
    {K K' : List (Option Lifetime)} (h : List.Forall₂ (KEnd_m257I Ξ) K K') :
    KillsLe_m257I Γ K K' := by
  induction h with
  | nil => exact fun _ h => by simp at h
  | @cons a a' K K' ha _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases ha with rfl | ⟨hd, _⟩
        · exact .inr (List.mem_cons_self ..)
        · exact .inl (hΓ _ hd)
      · exact (ih x hx).imp id (List.mem_cons_of_mem _)

/-- No hypothesis on the contexts: the only kill the ended walk adds is `∅`, dead everywhere. -/
theorem KillsLe_m257I.of_kEnd_symm {Ξ Γ : BC.LftCtx}
    {K K' : List (Option Lifetime)} (h : List.Forall₂ (KEnd_m257I Ξ) K K') :
    KillsLe_m257I Γ K' K := by
  induction h with
  | nil => exact fun _ h => by simp at h
  | @cons a a' K K' ha _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases ha with rfl | ⟨_, rfl⟩
        · exact .inr (List.mem_cons_self ..)
        · exact .inl (.emptyDead rfl)
      · exact (ih x hx).imp id (List.mem_cons_of_mem _)

/-- **A1 (forward)**: the ended type keeps the kills of the type, in any context in which the
    lifetimes dead in `Ξ` are dead. -/
theorem _root_.BorrowCheck.BC.Ty.EndLifetimes.tyRef_m257I {D : BC.DeclCtx} {Ξ Γ : BC.LftCtx} {τ τ' : BC.Ty}
    (h : BC.Ty.EndLifetimes D Ξ τ τ') (hΓ : ∀ a, BC.LftDead Ξ a → BC.LftDead Γ a) :
    TyRef_m257I Γ τ τ' := by
  intro π K hw
  obtain ⟨K', hw', hr⟩ := h.rwalk_left_m257I hw
  exact ⟨K', hw', KillsLe_m257I.of_kEnd hΓ hr⟩

/-- **A1 (backward)**: the type keeps the kills of the ended type, in ANY context. -/
theorem _root_.BorrowCheck.BC.Ty.EndLifetimes.tyRef_symm_m257I {D : BC.DeclCtx} {Ξ : BC.LftCtx} (Γ : BC.LftCtx)
    {τ τ' : BC.Ty} (h : BC.Ty.EndLifetimes D Ξ τ τ') : TyRef_m257I Γ τ' τ := by
  intro π K' hw
  obtain ⟨K, hw', hr⟩ := h.rwalk_right_m257I hw
  exact ⟨K, hw', KillsLe_m257I.of_kEnd_symm hr⟩

/-! ## A4. A lifetime that becomes live -/

/-- `TyRef_m257I Γ τ τ'` depends on `Γ` only through the deadness of the lifetimes of `τ`. -/
theorem TyRef_m257I.mono_on_lifetimes {Γ Γ' : BC.LftCtx} {τ τ' : BC.Ty}
    (hΓ : ∀ a, (a = none ∨ ∃ ℓ, a = some ℓ ∧ ℓ ∈ τ.lifetimes) → BC.LftDead Γ a →
      BC.LftDead Γ' a)
    (h : TyRef_m257I Γ τ τ') : TyRef_m257I Γ' τ τ' := by
  intro π K hw
  obtain ⟨K', hw', hk⟩ := h π K hw
  refine ⟨K', hw', ?_⟩
  intro a ha
  rcases hk a ha with hd | hm
  · refine .inl (hΓ a ?_ hd)
    cases a with
    | none => exact .inl rfl
    | some ℓ => exact .inr ⟨ℓ, rfl, hw.mem_lifetimes ha⟩
  · exact .inr hm

/-! ## A2. `Value.EndLifetimes` keeps `act_realized` -/

/-- Local copy of the private `Value.noLifetimeFor_read` (`Finish.lean`). -/
theorem Value.noLifetimeFor_read_m257I {Ξ : BC.LftCtx} {v r : Value} {P : PathElems}
    (hnone : v.noLifetimeFor Ξ) (hread : Read v P r) : r.noLifetimeFor Ξ := by
  induction hread with
  | base hP hv =>
      subst hP hv
      exact hnone
  | var hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone
  | derefBox hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone
  | derefMutBorrow hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2
  | cyclicMutBorrow hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2
  | pinnedMutBorrow hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2
  | virtualMutLoan hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2
  | fakeMutLoan hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2
  | bot hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone
  | deadMutBorrow hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2
  | deadShrBorrow hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2
  | shrLoan hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2
  | activatedResBorrow hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2
  | resLoan hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2.2.2
  | activatedResLoan hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2
  | cyclicResLoan hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2
  | fieldTuple hv hlookup hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih (hnone _ (List.mem_of_getElem? hlookup))
  | fieldAdt hv hlookup hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih (hnone _ (List.mem_of_getElem? hlookup))
  | ifThenElse hv hP _ ih =>
      subst hv hP
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone

/-- Inversion of an End landing on an activated reserved loan. -/
theorem Value.EndLifetimes.arl_right_inv_m257I {D : BC.DeclCtx} {Ξ : BC.LftCtx} {r : Value}
    {α β : Option Lifetime} {τ_p' τ_c' τ_f' : BC.Ty} {c' : Value}
    (h : r.EndLifetimes D Ξ (.activatedResLoan α τ_p' τ_c' β τ_f' c')) :
    ∃ τ_p τ_c τ_f c, r = .activatedResLoan α τ_p τ_c β τ_f c ∧
      BC.Ty.EndLifetimes D Ξ τ_f τ_f' ∧ c.EndLifetimes D Ξ c' := by
  cases h with
  | activatedResLoan hv hv' _ _ hf hc =>
      cases hv'
      exact ⟨_, _, _, _, hv, hf, hc⟩
  | _ => contradiction

/-- Inversion of an End landing on an activated reserved borrow. -/
theorem Value.EndLifetimes.arb_right_inv_m257I {D : BC.DeclCtx} {Ξ : BC.LftCtx} {r : Value}
    {α β : Option Lifetime} {τ_p' τ_f' : BC.Ty} {c' : Value}
    (h : r.EndLifetimes D Ξ (.activatedResBorrow α τ_p' β τ_f' c')) :
    ∃ τ_p τ_f c, r = .activatedResBorrow α τ_p β τ_f c ∧
      BC.Ty.EndLifetimes D Ξ τ_p τ_p' ∧ BC.Ty.EndLifetimes D Ξ τ_f τ_f' ∧
      c.EndLifetimes D Ξ c' := by
  cases h with
  | activatedResBorrow hv hv' hp hf hc =>
      cases hv'
      exact ⟨_, _, _, hv, hp, hf, hc⟩
  | _ => contradiction

/-- End keeps the live-reservation / activated-loan nodes, and the ended loan view is kept by
    the loan view (in ANY context; no cleanliness needed: the loan view reads stored lifetimes
    and stored types only). -/
theorem Value.EndLifetimes.resNode_loanView_m257I {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    (Γ : BC.LftCtx) {c c' : Value} (h : c.EndLifetimes D Ξ c') (hr : c.IsResNode_m257I) :
    c'.IsResNode_m257I ∧ TyRef_m257I Γ c'.loanView_m257I c.loanView_m257I ∧
      ((∀ a, BC.LftDead Ξ a → BC.LftDead Γ a) →
        TyRef_m257I Γ c.loanView_m257I c'.loanView_m257I) := by
  cases h with
  | @resLoan _ _ _ _ res _ _ _ _ _ β _ _ τ_f τ_f' τs τs' hv hv' _ _ hf hlen hs =>
      subst hv hv'
      cases res with
      | false => exact hr.elim
      | true =>
          have hlf := latestFuture.endLifetimes hf hlen hs
          exact ⟨trivial, TyRef_m257I.mutLoan (.inl rfl) (hlf.tyRef_symm_m257I Γ),
            fun hΓ => TyRef_m257I.mutLoan (.inl rfl) (hlf.tyRef_m257I hΓ)⟩
  | activatedResLoan hv hv' _ _ hf _ =>
      subst hv hv'
      exact ⟨trivial, TyRef_m257I.mutLoan (.inl rfl) (hf.tyRef_symm_m257I Γ),
        fun hΓ => TyRef_m257I.mutLoan (.inl rfl) (hf.tyRef_m257I hΓ)⟩
  | _ =>
      subst_vars
      exact hr.elim

/-- The fact at an activated reserved loan is kept when the child and the stored future are
    ended in parallel. -/
theorem Value.ArlOk_m257I.endLifetimes {D : BC.DeclCtx} {Ξ Γ : BC.LftCtx} {β : Option Lifetime}
    {τ_f τ_f' : BC.Ty} {c c' : Value} (hc : c.EndLifetimes D Ξ c') (hnone : c.noLifetimeFor Ξ)
    (hf : BC.Ty.EndLifetimes D Ξ τ_f τ_f') (hΓ : ∀ a, BC.LftDead Ξ a → BC.LftDead Γ a)
    (h : c.ArlOk_m257I Γ β τ_f) : c'.ArlOk_m257I Γ β τ_f' := by
  have hstore : TyRef_m257I Γ (.mutLoan (BC.LftVar.ofOpt β) τ_f)
      (.mutLoan (BC.LftVar.ofOpt β) τ_f') :=
    TyRef_m257I.mutLoan (.inl rfl) (hf.tyRef_m257I hΓ)
  rcases h with h | ⟨hr, h⟩
  · exact .inl ((((hc.spineView_clean_m275B hnone).tyRef_symm_m257I Γ).trans h).trans hstore)
  · obtain ⟨hr', hv, _⟩ := hc.resNode_loanView_m257I Γ hr
    exact .inr ⟨hr', (hv.trans h).trans hstore⟩

/-- **A2**: `Value.EndLifetimes` keeps `act_realized`, for a value storing no dead lifetime. -/
theorem Value.ActRealized_m257I.endLifetimes {D : BC.DeclCtx} {Ξ Γ : BC.LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') (hnone : v.noLifetimeFor Ξ)
    (hΓ : ∀ a, BC.LftDead Ξ a → BC.LftDead Γ a) (h : v.ActRealized_m257I Γ) :
    v'.ActRealized_m257I Γ := by
  constructor
  · intro Q α τ_p' τ_c' β τ_f' c' hread
    obtain ⟨r, hr, hrend⟩ := hend.read_right hread
    obtain ⟨τ_p, τ_c, τ_f, c, rfl, hf, hc⟩ := hrend.arl_right_inv_m257I
    have hn := Value.noLifetimeFor_read_m257I hnone hr
    simp only [Value.noLifetimeFor] at hn
    exact (h.1 Q α τ_p τ_c β τ_f c hr).endLifetimes hc hn.2.2 hf hΓ
  · intro Q α τ_p' β τ_f' c' hread
    obtain ⟨r, hr, hrend⟩ := hend.read_right hread
    obtain ⟨τ_p, τ_f, c, rfl, hp, hf, hc⟩ := hrend.arb_right_inv_m257I
    have hn := Value.noLifetimeFor_read_m257I hnone hr
    simp only [Value.noLifetimeFor] at hn
    exact (((hc.spineView_clean_m275B hn.2.2).tyRef_symm_m257I Γ).trans
      (h.2 Q α τ_p β τ_f c hr)).trans
      (TyRef_m257I.mutBorrow (hp.tyRef_m257I hΓ))

/-! ## A3. Renaming -/

theorem BC.LftVar.ofOpt_of_map_rename_m257I {σ : Lifetime → Lifetime} {α : Option BC.LftVar}
    {a : Option Lifetime} (h : α.map (BC.LftVar.rename σ) = BC.LftVar.ofOpt a) :
    ∃ a₀, α = BC.LftVar.ofOpt a₀ ∧ a = a₀.map σ := by
  cases α with
  | none =>
      cases a with
      | none => exact ⟨none, rfl, rfl⟩
      | some y => simp [BC.LftVar.ofOpt] at h
  | some x =>
      cases x with
      | free x =>
          cases a with
          | none => simp [BC.LftVar.ofOpt] at h
          | some y =>
              simp only [Option.map_some, BC.LftVar.rename, BC.LftVar.ofOpt, Option.some.injEq,
                BC.LftVar.free.injEq] at h
              exact ⟨some x, rfl, by simp [h]⟩
      | bound i =>
          cases a with
          | none => simp [BC.LftVar.ofOpt] at h
          | some y => simp [BC.LftVar.ofOpt, BC.LftVar.rename] at h

/-- A walk of the type gives a walk of the renamed type, with the kills renamed. -/
theorem RWalk_m257I.substLifetimes (σ : Lifetime → Lifetime) {τ : BC.Ty}
    {π : List RStep_m257I} {K : List (Option Lifetime)} (h : RWalk_m257I τ π K) :
    RWalk_m257I (τ.substLifetimes σ) π (K.map (Option.map σ)) := by
  induction h with
  | nil => exact .nil
  | box _ ih =>
      simp only [BC.Ty.substLifetimes]
      exact .box ih
  | mutBorrow _ ih =>
      simp only [BC.Ty.substLifetimes]
      exact .mutBorrow ih
  | resBorrow _ ih =>
      simp only [BC.Ty.substLifetimes]
      exact .resBorrow ih
  | tuple hk _ ih =>
      simp only [BC.Ty.substLifetimes]
      exact .tuple (by simp [List.getElem?_map, hk]) ih
  | cons hk _ ih =>
      simp only [BC.Ty.substLifetimes]
      exact .cons (by simp [List.getElem?_map, hk]) ih
  | @ite s b τ₀ τ₁ π K _ ih =>
      simp only [BC.Ty.substLifetimes]
      cases b with
      | true => exact .ite ih
      | false => exact .ite ih
  | @mutLoan α a τ π K hα _ ih =>
      subst hα
      simp only [BC.Ty.substLifetimes, List.map_cons]
      exact .mutLoan (BC.LftVar.map_rename_ofOpt σ a) ih
  | shrLoan _ ih =>
      simp only [BC.Ty.substLifetimes]
      exact .shrLoan ih
  | @resFut α β b τp τc τf π K hβ _ ih =>
      subst hβ
      simp only [BC.Ty.substLifetimes, List.map_cons]
      exact .resFut (BC.LftVar.map_rename_ofOpt σ b) ih
  | resCur _ ih =>
      simp only [BC.Ty.substLifetimes]
      exact .resCur ih

/-- A walk of the renamed type is the renaming of a walk of the type. -/
theorem RWalk_m257I.of_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ (τ : BC.Ty) {π : List RStep_m257I} {K' : List (Option Lifetime)},
      RWalk_m257I (τ.substLifetimes σ) π K' →
      ∃ K, RWalk_m257I τ π K ∧ K' = K.map (Option.map σ) := by
  intro τ
  induction τ using BC.Ty.induct with
  | lit l =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw
      exact ⟨[], .nil, rfl⟩
  | var name =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw
      exact ⟨[], .nil, rfl⟩
  | mutBorrow α τ_p τ_c _ ihc =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw with
      | nil => exact ⟨[], .nil, rfl⟩
      | mutBorrow hw =>
          obtain ⟨K, hK, rfl⟩ := ihc hw
          exact ⟨K, .mutBorrow hK, rfl⟩
  | mutLoan α τ ih =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw with
      | nil => exact ⟨[], .nil, rfl⟩
      | mutLoan he hw =>
          obtain ⟨a₀, rfl, rfl⟩ := BC.LftVar.ofOpt_of_map_rename_m257I he
          obtain ⟨K, hK, rfl⟩ := ih hw
          exact ⟨a₀ :: K, .mutLoan rfl hK, rfl⟩
  | shrBorrow α τ _ =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw
      exact ⟨[], .nil, rfl⟩
  | shrLoan α τ ih =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw with
      | nil => exact ⟨[], .nil, rfl⟩
      | shrLoan hw =>
          obtain ⟨K, hK, rfl⟩ := ih hw
          exact ⟨K, .shrLoan hK, rfl⟩
  | resBorrow α τ_p β τ_f ihp _ =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw with
      | nil => exact ⟨[], .nil, rfl⟩
      | resBorrow hw =>
          obtain ⟨K, hK, rfl⟩ := ihp hw
          exact ⟨K, .resBorrow hK, rfl⟩
  | resLoan α τ_p τ_c β τ_f _ ihc ihf =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw with
      | nil => exact ⟨[], .nil, rfl⟩
      | resFut he hw =>
          obtain ⟨b₀, rfl, rfl⟩ := BC.LftVar.ofOpt_of_map_rename_m257I he
          obtain ⟨K, hK, rfl⟩ := ihf hw
          exact ⟨b₀ :: K, .resFut rfl hK, rfl⟩
      | resCur hw =>
          obtain ⟨K, hK, rfl⟩ := ihc hw
          exact ⟨K, .resCur hK, rfl⟩
  | box τ ih =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw with
      | nil => exact ⟨[], .nil, rfl⟩
      | box hw =>
          obtain ⟨K, hK, rfl⟩ := ih hw
          exact ⟨K, .box hK, rfl⟩
  | tuple τs ih =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw with
      | nil => exact ⟨[], .nil, rfl⟩
      | tuple hk hw =>
          rw [List.getElem?_map] at hk
          obtain ⟨τ₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp hk
          obtain ⟨K, hK, rfl⟩ := ih τ₀ (List.mem_of_getElem? hk₀) hw
          exact ⟨K, .tuple hk₀ hK, rfl⟩
  | adt T αs τs _ =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw
      exact ⟨[], .nil, rfl⟩
  | cons T n τs υs _ ih =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw with
      | nil => exact ⟨[], .nil, rfl⟩
      | cons hk hw =>
          rw [List.getElem?_map] at hk
          obtain ⟨τ₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp hk
          obtain ⟨K, hK, rfl⟩ := ih τ₀ (List.mem_of_getElem? hk₀) hw
          exact ⟨K, .cons hk₀ hK, rfl⟩
  | bot τ _ =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw
      exact ⟨[], .nil, rfl⟩
  | fnPtr n C τs τ _ _ =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw
      exact ⟨[], .nil, rfl⟩
  | symbolic s l =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw
      exact ⟨[], .nil, rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro π K' hw
      simp only [BC.Ty.substLifetimes] at hw
      cases hw with
      | nil => exact ⟨[], .nil, rfl⟩
      | @ite _ b _ _ _ _ hw =>
          cases b with
          | true =>
              obtain ⟨K, hK, rfl⟩ := ih₀ hw
              exact ⟨K, .ite hK, rfl⟩
          | false =>
              obtain ⟨K, hK, rfl⟩ := ih₁ hw
              exact ⟨K, .ite hK, rfl⟩

/-- **A3 (types)**: a renaming keeps `TyRef`, as soon as it maps the lifetimes OF `τ` that are
    dead in `Γ` to lifetimes dead in `Γ'`. No injectivity: a collapse is covered. -/
theorem TyRef_m257I.substLifetimes {Γ Γ' : BC.LftCtx} (σ : Lifetime → Lifetime) {τ τ' : BC.Ty}
    (hσ : ∀ ℓ ∈ τ.lifetimes, BC.LftDead Γ (some ℓ) → BC.LftDead Γ' (some (σ ℓ)))
    (h : TyRef_m257I Γ τ τ') :
    TyRef_m257I Γ' (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  intro π K₁ hw
  obtain ⟨K, hK, rfl⟩ := RWalk_m257I.of_substLifetimes σ τ hw
  obtain ⟨K', hK', hk⟩ := h π K hK
  refine ⟨K'.map (Option.map σ), hK'.substLifetimes σ, ?_⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  rcases hk a ha with hd | hm
  · cases a with
    | none => exact .inl (.emptyDead rfl)
    | some ℓ => exact .inl (hσ ℓ (hK.mem_lifetimes ha) hd)
  · exact .inr (List.mem_map.mpr ⟨a, hm, rfl⟩)

/-- The rules' renamed context: a dead lifetime stays dead when `σ` collapses no dead lifetime
    with a live one (in particular when `σ` is injective). -/
theorem BC.LftDead.substLifetimes_m257I {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {ℓ : Lifetime}
    (hσ : ∀ ℓ' ∈ Γ.live, σ ℓ' ≠ σ ℓ) :
    BC.LftDead (Γ.substLifetimes σ) (some (σ ℓ)) := by
  refine .dead rfl ?_
  simp only [BC.LftCtx.substLifetimes, Finset.mem_image, not_exists, not_and]
  exact hσ

theorem TyRef_m257I.substLifetimes_ctx {Γ : BC.LftCtx} (σ : Lifetime → Lifetime) {τ τ' : BC.Ty}
    (hσ : ∀ ℓ ∈ τ.lifetimes, ℓ ∉ Γ.live → ∀ ℓ' ∈ Γ.live, σ ℓ' ≠ σ ℓ)
    (h : TyRef_m257I Γ τ τ') :
    TyRef_m257I (Γ.substLifetimes σ) (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  refine h.substLifetimes σ ?_
  intro ℓ hℓ hd
  cases hd with
  | dead he hn =>
      cases he
      exact BC.LftDead.substLifetimes_m257I (hσ ℓ hℓ hn)
  | emptyDead he => cases he

/-- Local copy of the private `Read.substLifetimes_inv` (`Sim/Reorg/Substitution.lean`). -/
theorem Read.substLifetimes_inv_m257I (σ : Lifetime → Lifetime) :
    ∀ (P : PathElems) {v w : Value}, Read (v.substLifetimes σ) P w →
      ∃ w₀, Read v P w₀ ∧ w₀.substLifetimes σ = w
  | [], v, _, h => ⟨v, .base rfl rfl, Read.det (.base rfl rfl) h⟩
  | e :: P, v, w, h => by
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      rw [Value.childAt_substLifetimes_tuD] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨w₀, hr₀, hw⟩ := Read.substLifetimes_inv_m257I σ P hr
      exact ⟨w₀, Read.cons_iff.mpr ⟨c₀, hc₀, hr₀⟩, hw⟩

theorem Value.substLifetimes_eq_arl_m257I {σ : Lifetime → Lifetime} {v : Value}
    {α' β' : Option Lifetime} {τ_p' τ_c' τ_f' : BC.Ty} {c' : Value}
    (h : v.substLifetimes σ = .activatedResLoan α' τ_p' τ_c' β' τ_f' c') :
    ∃ α τ_p τ_c β τ_f c, v = .activatedResLoan α τ_p τ_c β τ_f c ∧ β' = β.map σ ∧
      τ_f' = τ_f.substLifetimes σ ∧ c' = c.substLifetimes σ := by
  cases v with
  | activatedResLoan α τ_p τ_c β τ_f c =>
      simp only [Value.substLifetimes, Value.activatedResLoan.injEq] at h
      obtain ⟨-, -, -, rfl, rfl, rfl⟩ := h
      exact ⟨α, τ_p, τ_c, β, τ_f, c, rfl, rfl, rfl, rfl⟩
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | resLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

theorem Value.substLifetimes_eq_arb_m257I {σ : Lifetime → Lifetime} {v : Value}
    {α' β' : Option Lifetime} {τ_p' τ_f' : BC.Ty} {c' : Value}
    (h : v.substLifetimes σ = .activatedResBorrow α' τ_p' β' τ_f' c') :
    ∃ α τ_p β τ_f c, v = .activatedResBorrow α τ_p β τ_f c ∧ τ_p' = τ_p.substLifetimes σ ∧
      β' = β.map σ ∧ τ_f' = τ_f.substLifetimes σ ∧ c' = c.substLifetimes σ := by
  cases v with
  | activatedResBorrow α τ_p β τ_f c =>
      simp only [Value.substLifetimes, Value.activatedResBorrow.injEq] at h
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨α, τ_p, β, τ_f, c, rfl, rfl, rfl, rfl, rfl⟩
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at h
      | some => simp only [Value.substLifetimes, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | resLoan
  | activatedResLoan | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
      simp only [Value.substLifetimes, reduceCtorEq] at h

/-- Local copy of the private `latestFuture_substLifetimes`. -/
theorem latestFuture_substLifetimes_m257I (σ : Lifetime → Lifetime) (τ_f : BC.Ty)
    (τs : List BC.Ty) :
    latestFuture (τ_f.substLifetimes σ) (τs.map (BC.Ty.substLifetimes σ)) =
      (latestFuture τ_f τs).substLifetimes σ := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih => simpa [latestFuture] using ih τ

/-- A renaming keeps the live-reservation / activated-loan nodes and commutes with the loan
    view. -/
theorem Value.resNode_loanView_substLifetimes_m257I (σ : Lifetime → Lifetime) {c : Value}
    (hr : c.IsResNode_m257I) :
    (c.substLifetimes σ).IsResNode_m257I ∧
      (c.substLifetimes σ).loanView_m257I = c.loanView_m257I.substLifetimes σ := by
  cases c with
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      cases res with
      | false => exact hr.elim
      | true =>
          refine ⟨by simp only [Value.substLifetimes, Value.IsResNode_m257I], ?_⟩
          simp only [Value.substLifetimes, Value.loanView_m257I, BC.Ty.substLifetimes,
            BC.LftVar.map_rename_ofOpt, latestFuture_substLifetimes_m257I]
  | activatedResLoan α τ_p τ_c β τ_f v =>
      refine ⟨by simp only [Value.substLifetimes, Value.IsResNode_m257I], ?_⟩
      simp only [Value.substLifetimes, Value.loanView_m257I, BC.Ty.substLifetimes,
        BC.LftVar.map_rename_ofOpt]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hr.elim

/-- **A3 (values)**: a renaming keeps `act_realized`, as soon as it maps a lifetime dead in `Γ`
    to a lifetime dead in `Γ'`. No injectivity: a collapse is covered. -/
theorem Value.ActRealized_m257I.substLifetimes {Γ Γ' : BC.LftCtx} (σ : Lifetime → Lifetime)
    {v : Value} (hσ : ∀ ℓ, BC.LftDead Γ (some ℓ) → BC.LftDead Γ' (some (σ ℓ)))
    (h : v.ActRealized_m257I Γ) : (v.substLifetimes σ).ActRealized_m257I Γ' := by
  constructor
  · intro Q α' τ_p' τ_c' β' τ_f' c' hread
    obtain ⟨w₀, hr, hw⟩ := Read.substLifetimes_inv_m257I σ Q hread
    obtain ⟨α, τ_p, τ_c, β, τ_f, c, rfl, rfl, rfl, rfl⟩ := Value.substLifetimes_eq_arl_m257I hw
    have hst : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).substLifetimes σ =
        .mutLoan (BC.LftVar.ofOpt (β.map σ)) (τ_f.substLifetimes σ) := by
      simp only [BC.Ty.substLifetimes, BC.LftVar.map_rename_ofOpt]
    rcases h.1 Q α τ_p τ_c β τ_f c hr with hc | ⟨hres, hc⟩
    · refine .inl ?_
      rw [Value.spineView_substLifetimes_m275B, ← hst]
      exact hc.substLifetimes σ (fun ℓ _ => hσ ℓ)
    · obtain ⟨hres', hlv⟩ := Value.resNode_loanView_substLifetimes_m257I σ hres
      refine .inr ⟨hres', ?_⟩
      rw [hlv, ← hst]
      exact hc.substLifetimes σ (fun ℓ _ => hσ ℓ)
  · intro Q α' τ_p' β' τ_f' c' hread
    obtain ⟨w₀, hr, hw⟩ := Read.substLifetimes_inv_m257I σ Q hread
    obtain ⟨α, τ_p, β, τ_f, c, rfl, rfl, rfl, rfl, rfl⟩ := Value.substLifetimes_eq_arb_m257I hw
    have hst : (BC.Ty.mutBorrow (BC.LftVar.ofOpt β) τ_f τ_p).substLifetimes σ =
        .mutBorrow (BC.LftVar.ofOpt (β.map σ)) (τ_f.substLifetimes σ)
          (τ_p.substLifetimes σ) := by
      simp only [BC.Ty.substLifetimes, BC.LftVar.map_rename_ofOpt]
    unfold Value.ArbOk_m257I
    rw [Value.spineView_substLifetimes_m275B, ← hst]
    exact (h.2 Q α τ_p β τ_f c hr).substLifetimes σ (fun ℓ _ => hσ ℓ)

/-! ## A5. Switch expansion -/

/-- `π` with its `.branch s _` steps removed. -/
def RStep_m257I.stripBranch (s : SymbolicId) : List RStep_m257I → List RStep_m257I
  | [] => []
  | .branch s' c :: π => if s' = s then stripBranch s π else .branch s' c :: stripBranch s π
  | .deref :: π => .deref :: stripBranch s π
  | .field k :: π => .field k :: stripBranch s π
  | .res :: π => .res :: stripBranch s π

theorem RStep_m257I.stripBranch_same (s : SymbolicId) (c : Bool) (π : List RStep_m257I) :
    RStep_m257I.stripBranch s (.branch s c :: π) = RStep_m257I.stripBranch s π := by
  simp [RStep_m257I.stripBranch]

theorem RStep_m257I.stripBranch_ne {s s' : SymbolicId} (h : s ≠ s') (c : Bool)
    (π : List RStep_m257I) :
    RStep_m257I.stripBranch s (.branch s' c :: π) = .branch s' c :: RStep_m257I.stripBranch s π := by
  simp [RStep_m257I.stripBranch, Ne.symm h]

theorem RStep_m257I.branch_mem_cons {s : SymbolicId} {b : Bool} {st : RStep_m257I}
    {π : List RStep_m257I} (hst : ∀ c, RStep_m257I.branch s c = st → c = b)
    (h : ∀ c, RStep_m257I.branch s c ∈ π → c = b) :
    ∀ c, RStep_m257I.branch s c ∈ st :: π → c = b := by
  intro c hc
  rcases List.mem_cons.mp hc with he | hc
  · exact hst c he
  · exact h c hc

theorem RWalk_m257I.expand_nil_m257I {s : SymbolicId} {b : Bool} {τ : BC.Ty} :
    ∃ π, RWalk_m257I τ π [] ∧ RStep_m257I.stripBranch s π = [] ∧
      ∀ c, RStep_m257I.branch s c ∈ π → c = b :=
  ⟨[], .nil, rfl, fun _ hc => (List.not_mem_nil hc).elim⟩

/-- A walk of the expanded type comes from a walk of the type with the same kills, along a
    path that only adds `.branch s b` steps. -/
theorem _root_.BorrowCheck.BC.Ty.Expand.rwalk_right_m257I {s : SymbolicId} {b : Bool}
    {τ τ' : BC.Ty} (h : BC.Ty.Expand s b τ τ') {π' : List RStep_m257I}
    {K : List (Option Lifetime)} (hw : RWalk_m257I τ' π' K) :
    ∃ π, RWalk_m257I τ π K ∧ RStep_m257I.stripBranch s π = π' ∧
      ∀ c, RStep_m257I.branch s c ∈ π → c = b := by
  induction h generalizing π' K with
  | lit hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact RWalk_m257I.expand_nil_m257I
  | var hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact RWalk_m257I.expand_nil_m257I
  | @tuple τ τ' τs τs' hτ hτ' hlen _ ih =>
      subst hτ hτ'
      cases hw with
      | nil => exact RWalk_m257I.expand_nil_m257I
      | @tuple _ k υ _ _ hk hw =>
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          obtain ⟨π, hK, hs, hb⟩ := ih k (hlen ▸ hlt) hw
          exact ⟨.field k :: π, .tuple (List.getElem?_eq_getElem (hlen ▸ hlt)) hK,
            by rw [RStep_m257I.stripBranch, hs],
            RStep_m257I.branch_mem_cons (fun _ h => nomatch h) hb⟩
  | mutBorrow hτ hτ' _ _ _ ihc =>
      subst hτ hτ'
      cases hw with
      | nil => exact RWalk_m257I.expand_nil_m257I
      | mutBorrow hw =>
          obtain ⟨π, hK, hs, hb⟩ := ihc hw
          exact ⟨.deref :: π, .mutBorrow hK, by rw [RStep_m257I.stripBranch, hs],
            RStep_m257I.branch_mem_cons (fun _ h => nomatch h) hb⟩
  | shrBorrow hτ hτ' _ _ =>
      subst hτ hτ'
      cases hw
      exact RWalk_m257I.expand_nil_m257I
  | resBorrow hτ hτ' _ _ ihp _ =>
      subst hτ hτ'
      cases hw with
      | nil => exact RWalk_m257I.expand_nil_m257I
      | resBorrow hw =>
          obtain ⟨π, hK, hs, hb⟩ := ihp hw
          exact ⟨.deref :: π, .resBorrow hK, by rw [RStep_m257I.stripBranch, hs],
            RStep_m257I.branch_mem_cons (fun _ h => nomatch h) hb⟩
  | box hτ hτ' _ ih =>
      subst hτ hτ'
      cases hw with
      | nil => exact RWalk_m257I.expand_nil_m257I
      | box hw =>
          obtain ⟨π, hK, hs, hb⟩ := ih hw
          exact ⟨.deref :: π, .box hK, by rw [RStep_m257I.stripBranch, hs],
            RStep_m257I.branch_mem_cons (fun _ h => nomatch h) hb⟩
  | adt hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact RWalk_m257I.expand_nil_m257I
  | @cons τ τ' T n τs υs υs' hτ hτ' hlen _ ih =>
      subst hτ hτ'
      cases hw with
      | nil => exact RWalk_m257I.expand_nil_m257I
      | @cons _ _ _ _ k υ _ _ hk hw =>
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          obtain ⟨π, hK, hs, hb⟩ := ih k (hlen ▸ hlt) hw
          exact ⟨.field k :: π, .cons (List.getElem?_eq_getElem (hlen ▸ hlt)) hK,
            by rw [RStep_m257I.stripBranch, hs],
            RStep_m257I.branch_mem_cons (fun _ h => nomatch h) hb⟩
  | @mutLoan τ τ' α τ₀ τ₀' hτ hτ' _ ih =>
      subst hτ hτ'
      cases hw with
      | nil => exact RWalk_m257I.expand_nil_m257I
      | mutLoan he hw =>
          obtain rfl := BC.LftVar.monadLift_eq_ofOpt_iff.mp he
          obtain ⟨π, hK, hs, hb⟩ := ih hw
          exact ⟨π, .mutLoan (BC.LftVar.monadLift_eq_ofOpt α) hK, hs, hb⟩
  | shrLoan hτ hτ' _ ih =>
      subst hτ hτ'
      cases hw with
      | nil => exact RWalk_m257I.expand_nil_m257I
      | shrLoan hw =>
          obtain ⟨π, hK, hs, hb⟩ := ih hw
          exact ⟨π, .shrLoan hK, hs, hb⟩
  | @resLoan τ τ' α β τ_p τ_c τ_f τ_p' τ_c' τ_f' hτ hτ' _ _ _ _ ihc ihf =>
      subst hτ hτ'
      cases hw with
      | nil => exact RWalk_m257I.expand_nil_m257I
      | resFut he hw =>
          obtain rfl := BC.LftVar.monadLift_eq_ofOpt_iff.mp he
          obtain ⟨π, hK, hs, hb⟩ := ihf hw
          exact ⟨π, .resFut (BC.LftVar.monadLift_eq_ofOpt β) hK, hs, hb⟩
      | resCur hw =>
          obtain ⟨π, hK, hs, hb⟩ := ihc hw
          exact ⟨.res :: π, .resCur hK, by rw [RStep_m257I.stripBranch, hs],
            RStep_m257I.branch_mem_cons (fun _ h => nomatch h) hb⟩
  | bot hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact RWalk_m257I.expand_nil_m257I
  | fnPtr hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact RWalk_m257I.expand_nil_m257I
  | symbolic hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact RWalk_m257I.expand_nil_m257I
  | ifThenElseTrue hτ hb _ ih =>
      subst hτ
      obtain ⟨π, hK, hs, hbr⟩ := ih hw
      refine ⟨.branch s true :: π, .ite hK, by rw [RStep_m257I.stripBranch_same, hs],
        RStep_m257I.branch_mem_cons (fun c h => ?_) hbr⟩
      cases h
      exact hb.symm
  | ifThenElseFalse hτ hb _ ih =>
      subst hτ
      obtain ⟨π, hK, hs, hbr⟩ := ih hw
      refine ⟨.branch s false :: π, .ite hK, by rw [RStep_m257I.stripBranch_same, hs],
        RStep_m257I.branch_mem_cons (fun c h => ?_) hbr⟩
      cases h
      exact hb.symm
  | @ifThenElseOther τ τ' τ₀ τ₁ τ₀' τ₁' s' hτ hne hτ' _ _ ih₀ ih₁ =>
      subst hτ hτ'
      cases hw with
      | nil => exact RWalk_m257I.expand_nil_m257I
      | @ite _ c _ _ _ _ hw =>
          cases c with
          | true =>
              obtain ⟨π, hK, hs, hbr⟩ := ih₀ hw
              refine ⟨.branch s' true :: π, .ite hK,
                by rw [RStep_m257I.stripBranch_ne hne, hs],
                RStep_m257I.branch_mem_cons (fun c h => ?_) hbr⟩
              cases h
              exact (hne rfl).elim
          | false =>
              obtain ⟨π, hK, hs, hbr⟩ := ih₁ hw
              refine ⟨.branch s' false :: π, .ite hK,
                by rw [RStep_m257I.stripBranch_ne hne, hs],
                RStep_m257I.branch_mem_cons (fun c h => ?_) hbr⟩
              cases h
              exact (hne rfl).elim

/-- A walk of the type all of whose `.branch s _` steps choose `b` gives a walk of the expanded
    type along the stripped path, with the same kills. -/
theorem _root_.BorrowCheck.BC.Ty.Expand.rwalk_left_m257I {s : SymbolicId} {b : Bool}
    {τ τ' : BC.Ty} (h : BC.Ty.Expand s b τ τ') {π : List RStep_m257I}
    {K : List (Option Lifetime)} (hw : RWalk_m257I τ π K)
    (hbr : ∀ c, RStep_m257I.branch s c ∈ π → c = b) :
    RWalk_m257I τ' (RStep_m257I.stripBranch s π) K := by
  induction h generalizing π K with
  | lit hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact .nil
  | var hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact .nil
  | @tuple τ τ' τs τs' hτ hτ' hlen _ ih =>
      subst hτ hτ'
      cases hw with
      | nil => exact .nil
      | @tuple _ k υ _ _ hk hw =>
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          rw [RStep_m257I.stripBranch]
          exact .tuple (List.getElem?_eq_getElem (hlen ▸ hlt))
            (ih k hlt hw (fun c hc => hbr c (List.mem_cons_of_mem _ hc)))
  | mutBorrow hτ hτ' _ _ _ ihc =>
      subst hτ hτ'
      cases hw with
      | nil => exact .nil
      | mutBorrow hw =>
          rw [RStep_m257I.stripBranch]
          exact .mutBorrow (ihc hw (fun c hc => hbr c (List.mem_cons_of_mem _ hc)))
  | shrBorrow hτ hτ' _ _ =>
      subst hτ hτ'
      cases hw
      exact .nil
  | resBorrow hτ hτ' _ _ ihp _ =>
      subst hτ hτ'
      cases hw with
      | nil => exact .nil
      | resBorrow hw =>
          rw [RStep_m257I.stripBranch]
          exact .resBorrow (ihp hw (fun c hc => hbr c (List.mem_cons_of_mem _ hc)))
  | box hτ hτ' _ ih =>
      subst hτ hτ'
      cases hw with
      | nil => exact .nil
      | box hw =>
          rw [RStep_m257I.stripBranch]
          exact .box (ih hw (fun c hc => hbr c (List.mem_cons_of_mem _ hc)))
  | adt hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact .nil
  | @cons τ τ' T n τs υs υs' hτ hτ' hlen _ ih =>
      subst hτ hτ'
      cases hw with
      | nil => exact .nil
      | @cons _ _ _ _ k υ _ _ hk hw =>
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          rw [RStep_m257I.stripBranch]
          exact .cons (List.getElem?_eq_getElem (hlen ▸ hlt))
            (ih k hlt hw (fun c hc => hbr c (List.mem_cons_of_mem _ hc)))
  | @mutLoan τ τ' α τ₀ τ₀' hτ hτ' _ ih =>
      subst hτ hτ'
      cases hw with
      | nil => exact .nil
      | mutLoan he hw => exact .mutLoan he (ih hw hbr)
  | shrLoan hτ hτ' _ ih =>
      subst hτ hτ'
      cases hw with
      | nil => exact .nil
      | shrLoan hw => exact .shrLoan (ih hw hbr)
  | @resLoan τ τ' α β τ_p τ_c τ_f τ_p' τ_c' τ_f' hτ hτ' _ _ _ _ ihc ihf =>
      subst hτ hτ'
      cases hw with
      | nil => exact .nil
      | resFut he hw => exact .resFut he (ihf hw hbr)
      | resCur hw =>
          rw [RStep_m257I.stripBranch]
          exact .resCur (ihc hw (fun c hc => hbr c (List.mem_cons_of_mem _ hc)))
  | bot hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact .nil
  | fnPtr hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact .nil
  | symbolic hτ hτ' =>
      subst hτ hτ'
      cases hw
      exact .nil
  | ifThenElseTrue hτ hb _ ih =>
      subst hτ
      cases hw with
      | nil => exact .nil
      | @ite _ c _ _ _ _ hw =>
          have hc : c = true := (hbr c (List.mem_cons_self ..)).trans hb
          subst hc
          rw [RStep_m257I.stripBranch_same]
          exact ih hw (fun c hc => hbr c (List.mem_cons_of_mem _ hc))
  | ifThenElseFalse hτ hb _ ih =>
      subst hτ
      cases hw with
      | nil => exact .nil
      | @ite _ c _ _ _ _ hw =>
          have hc : c = false := (hbr c (List.mem_cons_self ..)).trans hb
          subst hc
          rw [RStep_m257I.stripBranch_same]
          exact ih hw (fun c hc => hbr c (List.mem_cons_of_mem _ hc))
  | @ifThenElseOther τ τ' τ₀ τ₁ τ₀' τ₁' s' hτ hne hτ' _ _ ih₀ ih₁ =>
      subst hτ hτ'
      cases hw with
      | nil => exact .nil
      | @ite _ c _ _ _ _ hw =>
          rw [RStep_m257I.stripBranch_ne hne]
          cases c with
          | true => exact .ite (ih₀ hw (fun c hc => hbr c (List.mem_cons_of_mem _ hc)))
          | false => exact .ite (ih₁ hw (fun c hc => hbr c (List.mem_cons_of_mem _ hc)))

/-- **A5**: a switch expansion applied IN PARALLEL keeps `TyRef` (no extra hypothesis: the
    walk of `τ₁` is chosen along the `b` branches, where `τ₂` can be expanded too). -/
theorem TyRef_m257I.expand {Γ : BC.LftCtx} {s : SymbolicId} {b : Bool}
    {τ₁ τ₁' τ₂ τ₂' : BC.Ty} (h₁ : BC.Ty.Expand s b τ₁ τ₁') (h₂ : BC.Ty.Expand s b τ₂ τ₂')
    (h : TyRef_m257I Γ τ₁ τ₂) : TyRef_m257I Γ τ₁' τ₂' := by
  intro π' K hw
  obtain ⟨π, hK, rfl, hbr⟩ := h₁.rwalk_right_m257I hw
  obtain ⟨K₂, hK₂, hk⟩ := h π K hK
  exact ⟨K₂, h₂.rwalk_left_m257I hK₂ hbr, hk⟩

end BorrowCheck.LLBCA

/-! Ported from the scratch file `M257IEndScratch.lean` (investigator m257I). -/
/-! Scratch (m257I, End rules): the candidate conjunct `Env.ActRealized_m257I` is carried by the
    LLBCα End rules that rewrite one node at a path.

    B1 `Write.tyRef_spineView_m275B` (was `Write.tyRef_toBC_m257I`), `Write.loanView_m257I`: view
    congruence under a write.
    B2 `Write.actRealized_m257I`: `act_realized` under a write.
    B3 the per-node facts of `mutBorrowKill`, `fakeMutLoan`, `mutBorrowKeep`, `resBorrowActivate`.
    B4 the environment level for `mutBorrowKill` and `resBorrowActivate`. -/

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ## More congruences of `TyRef_m257I` -/

theorem TyRef_m257I.mutLoan' {Γ : BC.LftCtx} {α : Option BC.LftVar} {τ τ' : BC.Ty}
    (h : TyRef_m257I Γ τ τ') : TyRef_m257I Γ (.mutLoan α τ) (.mutLoan α τ') := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | mutLoan he hw =>
      obtain ⟨K', hw', hk⟩ := h _ _ hw
      exact ⟨_ :: K', .mutLoan he hw', hk.cons⟩

theorem TyRef_m257I.shrLoan {Γ : BC.LftCtx} {α α' : Option BC.LftVar} {τ τ' : BC.Ty}
    (h : TyRef_m257I Γ τ τ') : TyRef_m257I Γ (.shrLoan α τ) (.shrLoan α' τ') := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | shrLoan hw =>
      obtain ⟨K', hw', hk⟩ := h _ _ hw
      exact ⟨K', .shrLoan hw', hk⟩

theorem TyRef_m257I.resBorrow {Γ : BC.LftCtx} {α α' β β' : Option BC.LftVar} {c c' f f' : BC.Ty}
    (h : TyRef_m257I Γ c c') : TyRef_m257I Γ (.resBorrow α c β f) (.resBorrow α' c' β' f') := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | resBorrow hw =>
      obtain ⟨K', hw', hk⟩ := h _ _ hw
      exact ⟨K', .resBorrow hw', hk⟩

/-- A reserved loan type: congruent in its current and its future; the future lifetime is kept, or
    erased when dead. -/
theorem TyRef_m257I.resLoan {Γ : BC.LftCtx} {α α' : Option BC.LftVar} {b b' : Option Lifetime}
    {p p' c c' f f' : BC.Ty} (hb : b = b' ∨ BC.LftDead Γ b) (hc : TyRef_m257I Γ c c')
    (hf : TyRef_m257I Γ f f') :
    TyRef_m257I Γ (.resLoan α p c (BC.LftVar.ofOpt b) f)
      (.resLoan α' p' c' (BC.LftVar.ofOpt b') f') := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | resFut he hw =>
      obtain rfl := BC.LftVar.ofOpt_inj.mp he
      obtain ⟨K', hw', hk⟩ := hf _ _ hw
      refine ⟨b' :: K', .resFut rfl hw', ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases hb with rfl | hd
        · exact .inr (List.mem_cons_self ..)
        · exact .inl hd
      · rcases hk x hx with hd | hm
        · exact .inl hd
        · exact .inr (List.mem_cons_of_mem _ hm)
  | resCur hw =>
      obtain ⟨K', hw', hk⟩ := hc _ _ hw
      exact ⟨K', .resCur hw', hk⟩

/-- A reserved loan type is congruent in its current (same future, any future lifetime). -/
theorem TyRef_m257I.resLoanCur {Γ : BC.LftCtx} {α α' β : Option BC.LftVar}
    {p p' c c' f : BC.Ty} (hc : TyRef_m257I Γ c c') :
    TyRef_m257I Γ (.resLoan α p c β f) (.resLoan α' p' c' β f) := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | resFut he hw => exact ⟨_, .resFut he hw, KillsLe_m257I.refl Γ _⟩
  | resCur hw =>
      obtain ⟨K', hw', hk⟩ := hc _ _ hw
      exact ⟨K', .resCur hw', hk⟩

theorem TyRef_m257I.ite {Γ : BC.LftCtx} {s : SymbolicId} {τ₀ τ₀' τ₁ τ₁' : BC.Ty}
    (h₀ : TyRef_m257I Γ τ₀ τ₀') (h₁ : TyRef_m257I Γ τ₁ τ₁') :
    TyRef_m257I Γ (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ₀' τ₁') := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | @ite _ b _ _ _ _ hw =>
      cases b with
      | true =>
          obtain ⟨K', hw', hk⟩ := h₀ _ _ hw
          exact ⟨K', .ite (b := true) hw', hk⟩
      | false =>
          obtain ⟨K', hw', hk⟩ := h₁ _ _ hw
          exact ⟨K', .ite (b := false) hw', hk⟩

/-- A tuple type with one component replaced. -/
theorem TyRef_m257I.tupleSet {Γ : BC.LftCtx} {τs : List BC.Ty} {i : Nat} {τ τ' : BC.Ty}
    (hi : τs[i]? = some τ) (h : TyRef_m257I Γ τ' τ) :
    TyRef_m257I Γ (.tuple (τs.set i τ')) (.tuple τs) := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | @tuple _ k υ _ _ hk hw =>
      by_cases hik : i = k
      · subst hik
        have hlt : i < τs.length := (List.getElem?_eq_some_iff.mp hi).1
        have hυ : υ = τ' := by
          rw [List.getElem?_set_self hlt] at hk
          exact (Option.some.inj hk).symm
        subst hυ
        obtain ⟨K', hw', hk'⟩ := h _ _ hw
        exact ⟨K', .tuple hi hw', hk'⟩
      · rw [List.getElem?_set_ne hik] at hk
        exact ⟨K, .tuple hk hw, KillsLe_m257I.refl Γ K⟩

/-- An unfolded ADT type with one component replaced. -/
theorem TyRef_m257I.consSet {Γ : BC.LftCtx} {T : String} {n : Nat} {τs υs : List BC.Ty} {i : Nat}
    {τ τ' : BC.Ty} (hi : υs[i]? = some τ) (h : TyRef_m257I Γ τ' τ) :
    TyRef_m257I Γ (.cons T n τs (υs.set i τ')) (.cons T n τs υs) := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩
  | @cons _ _ _ _ k υ _ _ hk hw =>
      by_cases hik : i = k
      · subst hik
        have hlt : i < υs.length := (List.getElem?_eq_some_iff.mp hi).1
        have hυ : υ = τ' := by
          rw [List.getElem?_set_self hlt] at hk
          exact (Option.some.inj hk).symm
        subst hυ
        obtain ⟨K', hw', hk'⟩ := h _ _ hw
        exact ⟨K', .cons hi hw', hk'⟩
      · rw [List.getElem?_set_ne hik] at hk
        exact ⟨K, .cons hk hw, KillsLe_m257I.refl Γ K⟩

/-! ## One step of a write -/

/-- What one step of a write (the child `c` at `e` of `v` replaced by `c'`) does to the view, the
    loan view, and the activated head. -/
structure Value.StepOk_m257I (Γ : BC.LftCtx) (v : Value) (e : PathElem) (c c' : Value) :
    Prop where
  view : TyRef_m257I Γ c'.spineView_m275B c.spineView_m275B →
    TyRef_m257I Γ (v.setChildTuD e c').spineView_m275B v.spineView_m275B
  res : v.IsResNode_m257I → (v.setChildTuD e c').IsResNode_m257I ∧
    (v.setChildTuD e c').loanView_m257I = v.loanView_m257I
  arl : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (x : Value), v.setChildTuD e c' = .activatedResLoan α τ_p τ_c β τ_f x →
    v = .activatedResLoan α τ_p τ_c β τ_f c ∧ x = c'
  arb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (x : Value), v.setChildTuD e c' = .activatedResBorrow α τ_p β τ_f x →
    v = .activatedResBorrow α τ_p β τ_f c ∧ x = c'


theorem Value.StepOk_m257I.plain {Γ : BC.LftCtx} {v : Value} {e : PathElem} {c c' : Value}
    (hview : TyRef_m257I Γ c'.spineView_m275B c.spineView_m275B →
      TyRef_m257I Γ (v.setChildTuD e c').spineView_m275B v.spineView_m275B)
    (hres : ¬ v.IsResNode_m257I)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (x : Value), v.setChildTuD e c' ≠ .activatedResLoan α τ_p τ_c β τ_f x)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (x : Value), v.setChildTuD e c' ≠ .activatedResBorrow α τ_p β τ_f x) :
    Value.StepOk_m257I Γ v e c c' :=
  ⟨hview, fun h => (hres h).elim,
    fun α τ_p τ_c β τ_f x hx => (ha α τ_p τ_c β τ_f x hx).elim,
    fun α τ_p β τ_f x hx => (hb α τ_p β τ_f x hx).elim⟩

/-- **One step of a write.** -/
theorem Value.stepOk_m257I (Γ : BC.LftCtx) {v c : Value} {e : PathElem} (c' : Value)
    (h : v.childAt e = some c) : Value.StepOk_m257I Γ v e c c' := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | var a u =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
            id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | box u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact hc.box)
            id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | mutBorrow ℓ α₀ α τ_p_0 τ_p u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact hc.mutBorrow)
            id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
            id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c u =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
            id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h
  | virtualMutLoan α₀ α u τ_f τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
            id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | fakeMutLoan α u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact hc.mutLoan')
            id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | shrLoan vis ℓ α u =>
      cases e with
      | loan =>
          cases vis with
          | true =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact hc.shrLoan)
                id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
          | false =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact hc)
                id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs u =>
      cases e with
      | loan =>
          cases vis with
          | true =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
                id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
          | false =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
                id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | ifThenElse s b u τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          cases b with
          | true =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact by simpa using hc.ite (TyRef_m257I.refl _ _))
                id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
          | false =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact by simpa using (TyRef_m257I.refl _ _).ite hc)
                id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h
  | bot o τ =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
      | some u =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
                id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
      | some u =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
                id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
      | some u =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
                id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h
  | activatedResBorrow α τ_p β τ_f u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          refine ⟨(fun _ => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _), fun hr => hr.elim,
            by intros; simp [Value.setChildTuD] at *, ?_⟩
          intro α' τ_p' β' τ_f' x hx
          simp only [Value.setChildTuD, Value.activatedResBorrow.injEq] at hx
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
          exact ⟨rfl, rfl⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | activatedResLoan α τ_p τ_c β τ_f u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          refine ⟨(fun _ => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _), fun _ => ⟨trivial, rfl⟩,
            ?_, by intros; simp [Value.setChildTuD] at *⟩
          intro α' τ_p' τ_c' β' τ_f' x hx
          simp only [Value.setChildTuD, Value.activatedResLoan.injEq] at hx
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hx
          exact ⟨rfl, rfl⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | resLoan res ℓ α₀ α τ_p u vis β₀ β τ_f τs =>
      cases e with
      | loan =>
          cases res with
          | true =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact ⟨fun hc => by
                  simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.resLoanCur hc,
                fun _ => ⟨trivial, rfl⟩,
                by intros; simp [Value.setChildTuD] at *, by intros; simp [Value.setChildTuD] at *⟩
          | false =>
              cases vis with
              | true =>
                  simp only [Value.childAt, Option.some.injEq] at h
                  subst h
                  exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
                    id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
              | false =>
                  simp only [Value.childAt, Option.some.injEq] at h
                  subst h
                  exact .plain (fun hc => by simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
                    id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          exact .plain (fun hc => by
              simp only [Value.setChildTuD, Value.spineView_m275B, List.map_set]
              exact TyRef_m257I.tupleSet (by simp [h]) hc)
            id (by intros; simp [Value.setChildTuD]) (by intros; simp [Value.setChildTuD])
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h
  | adt T n cn hd τs vs ηs ζ φ =>
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          cases cn with
          | true =>
              exact .plain (fun hc => by
                  simp only [Value.setChildTuD, Value.spineView_m275B, List.map_set]
                  exact TyRef_m257I.consSet (by simp [h]) hc)
                id (by intros; simp [Value.setChildTuD])
                (by intros; simp [Value.setChildTuD])
          | false =>
              cases hd with
              | none =>
                  exact .plain (fun hc => by
                      simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
                    id (by intros; simp [Value.setChildTuD])
                    (by intros; simp [Value.setChildTuD])
              | some hd =>
                  obtain ⟨αs, θ₀⟩ := hd
                  exact .plain (fun hc => by
                      simp only [Value.setChildTuD, Value.spineView_m275B]; exact TyRef_m257I.refl _ _)
                    id (by intros; simp [Value.setChildTuD])
                    (by intros; simp [Value.setChildTuD])
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h

/-! ## B1: view congruence under a write -/

theorem Read.nil_eq_m257I {v w : Value} (h : Read v [] w) : w = v := by
  cases h with
  | base _ hv => exact hv
  | var _ hp | derefBox _ hp | derefMutBorrow _ hp | cyclicMutBorrow _ hp
  | pinnedMutBorrow _ hp | virtualMutLoan _ hp | fakeMutLoan _ hp | bot _ hp
  | deadMutBorrow _ hp | deadShrBorrow _ hp | shrLoan _ hp | activatedResBorrow _ hp
  | resLoan _ hp | activatedResLoan _ hp | cyclicResLoan _ hp | ifThenElse _ hp => cases hp
  | fieldTuple _ _ hp | fieldAdt _ _ hp => cases hp

/-- **B1 (view).** Replacing the node `n` at `P` by a node `n'` whose spine view keeps no more
    kills than `n`'s gives a root whose spine view keeps no more kills than the old root's (round
    m275B: the spine view, `Write.tyRef_toBC_m257I` before). -/
theorem Write.tyRef_spineView_m275B {Γ : BC.LftCtx} {root root' n n' : Value} {P : PathElems}
    (hr : Read root P n) (hw : Write root P n' root')
    (h : TyRef_m257I Γ n'.spineView_m275B n.spineView_m275B) :
    TyRef_m257I Γ root'.spineView_m275B root.spineView_m275B := by
  induction P generalizing root root' with
  | nil =>
      obtain rfl := hw.nil_eq_tuD
      obtain rfl := hr.nil_eq_m257I
      exact h
  | cons e S ih =>
      obtain ⟨c, c', hc, hw', rfl⟩ := hw.cons_tuD
      obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c = c₀ := Option.some.inj (hc.symm.trans hc₀)
      exact (Value.stepOk_m257I Γ c' hc).view (ih hr' hw')

/-- **B1 (loan view), strict write.** A write strictly below a live reservation / an activated
    reserved loan keeps it one, with the same loan view (round m275B: no view hypothesis; the loan
    view of a non-reservation node, its `toBC`, is no longer read). -/
theorem Write.loanView_m257I {root root' n n' : Value} {P : PathElems}
    (hr : Read root P n) (hw : Write root P n' root') (hP : P ≠ []) :
    root.IsResNode_m257I →
      root'.IsResNode_m257I ∧ root'.loanView_m257I = root.loanView_m257I := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons e S =>
      obtain ⟨c, c', hc, hw', rfl⟩ := hw.cons_tuD
      obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c = c₀ := Option.some.inj (hc.symm.trans hc₀)
      exact (Value.stepOk_m257I BC.LftCtx.empty c' hc).res

/-- **B1 (head condition).** The head condition at the rewritten node gives the head condition at
    the root, whatever the path. -/
theorem Write.headCond_m257I {Γ : BC.LftCtx} {root root' n n' : Value} {P : PathElems}
    (hr : Read root P n) (hw : Write root P n' root')
    (hh : n.IsResNode_m257I →
      n'.IsResNode_m257I ∧ TyRef_m257I Γ n'.loanView_m257I n.loanView_m257I) :
    root.IsResNode_m257I →
      root'.IsResNode_m257I ∧ TyRef_m257I Γ root'.loanView_m257I root.loanView_m257I := by
  by_cases hP : P = []
  · subst hP
    obtain rfl := hw.nil_eq_tuD
    obtain rfl := hr.nil_eq_m257I
    exact hh
  · intro hres
    obtain ⟨hres', hl⟩ := Write.loanView_m257I hr hw hP hres
    exact ⟨hres', TyRef_m257I.of_eq hl⟩

/-! ## B2: `act_realized` under a write -/

/-- A node read after a write is inside the written node, or was already read (off the path), or
    is a node above the path with one child rewritten. -/
theorem Write.read_cases_m257I {root root' n n' X : Value} {P Q : PathElems}
    (hr : Read root P n) (hw : Write root P n' root') (hx : Read root' Q X) :
    (∃ Q', Read n' Q' X) ∨ Read root Q X ∨
      ∃ (e : PathElem) (S : PathElems) (v₁ c c' : Value), Read root Q v₁ ∧
        v₁.childAt e = some c ∧ Read c S n ∧ Write c S n' c' ∧ X = v₁.setChildTuD e c' := by
  by_cases h1 : P <+: Q
  · obtain ⟨Q', rfl⟩ := h1
    exact .inl ⟨Q', (Read.append_iff_cE2 hw.readback).mp hx⟩
  · by_cases h2 : Q <+: P
    · obtain ⟨T, rfl⟩ := h2
      cases T with
      | nil => exact (h1 (by simp)).elim
      | cons e S =>
          obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := Write.split hw
          have hx' : Read root' (Q ++ []) X := by simpa using hx
          obtain rfl := ((Read.append_iff_cE2 hw₀.readback).mp hx').nil_eq_m257I
          obtain ⟨c, c', hc, hw', rfl⟩ := hw₁.cons_tuD
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp ((Read.append_iff_cE2 hr₁).mp hr)
          obtain rfl : c = c₀ := Option.some.inj (hc.symm.trans hc₀)
          exact .inr (.inr ⟨e, S, v₁, c, c', hr₁, hc, hr', hw', rfl⟩)
    · exact .inr (.inl ((hw.read_disjoint_value ⟨h1, h2⟩).mp hx))

/-- The pull of the fact at an activated reserved borrow. -/
theorem Value.ArbOk_m257I.of_pull {Γ : BC.LftCtx} {τ_p : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {w w' : Value} (h : w.ArbOk_m257I Γ τ_p β τ_f)
    (hv : TyRef_m257I Γ w'.spineView_m275B w.spineView_m275B) : w'.ArbOk_m257I Γ τ_p β τ_f :=
  hv.trans h

/-- **B2.** `act_realized` is carried by a write of a node whose view (and, at a live reservation
    or an activated reserved loan, whose loan view) keeps no more kills than the overwritten
    node's, and which is itself `act_realized`. -/
theorem Write.actRealized_m257I {Γ : BC.LftCtx} {root root' n n' : Value} {P : PathElems}
    (hr : Read root P n) (hw : Write root P n' root')
    (hroot : root.ActRealized_m257I Γ) (hn' : n'.ActRealized_m257I Γ)
    (h : TyRef_m257I Γ n'.spineView_m275B n.spineView_m275B)
    (hh : n.IsResNode_m257I →
      n'.IsResNode_m257I ∧ TyRef_m257I Γ n'.loanView_m257I n.loanView_m257I) :
    root'.ActRealized_m257I Γ := by
  constructor
  · intro Q α τ_p τ_c β τ_f x hx
    rcases Write.read_cases_m257I hr hw hx with ⟨Q', hx'⟩ | hx' |
      ⟨e, S, v₁, c, c', hr₁, hc, hr', hw', heq⟩
    · exact hn'.1 Q' α τ_p τ_c β τ_f x hx'
    · exact hroot.1 Q α τ_p τ_c β τ_f x hx'
    · obtain ⟨rfl, rfl⟩ := (Value.stepOk_m257I Γ c' hc).arl α τ_p τ_c β τ_f x heq.symm
      exact (hroot.1 Q α τ_p τ_c β τ_f c hr₁).of_pull (Write.tyRef_spineView_m275B hr' hw' h)
        (Write.headCond_m257I hr' hw' hh)
  · intro Q α τ_p β τ_f x hx
    rcases Write.read_cases_m257I hr hw hx with ⟨Q', hx'⟩ | hx' |
      ⟨e, S, v₁, c, c', hr₁, hc, hr', hw', heq⟩
    · exact hn'.2 Q' α τ_p β τ_f x hx'
    · exact hroot.2 Q α τ_p β τ_f x hx'
    · obtain ⟨rfl, rfl⟩ := (Value.stepOk_m257I Γ c' hc).arb α τ_p β τ_f x heq.symm
      exact (hroot.2 Q α τ_p β τ_f c hr₁).of_pull (Write.tyRef_spineView_m275B hr' hw' h)

/-! ## B3: the per-node facts of the End rules -/

theorem Value.ActRealized_m257I.of_read {Γ : BC.LftCtx} {v w : Value} {P : PathElems}
    (hr : Read v P w) (h : v.ActRealized_m257I Γ) : w.ActRealized_m257I Γ :=
  ⟨fun Q α τ_p τ_c β τ_f c hx => h.1 (P ++ Q) α τ_p τ_c β τ_f c (hr.append hx),
    fun Q α τ_p β τ_f c hx => h.2 (P ++ Q) α τ_p β τ_f c (hr.append hx)⟩

/-- `act_realized` from the children and the head. -/
theorem Value.ActRealized_m257I.intro_children {Γ : BC.LftCtx} {v : Value}
    (hc : ∀ (e : PathElem) (c : Value), v.childAt e = some c → c.ActRealized_m257I Γ)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), v = .activatedResLoan α τ_p τ_c β τ_f c → c.ArlOk_m257I Γ β τ_f)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), v = .activatedResBorrow α τ_p β τ_f c → c.ArbOk_m257I Γ τ_p β τ_f) :
    v.ActRealized_m257I Γ := by
  constructor
  · intro Q α τ_p τ_c β τ_f c hx
    cases Q with
    | nil => exact ha α τ_p τ_c β τ_f c hx.nil_eq_m257I.symm
    | cons e Q' =>
        obtain ⟨c₀, hc₀, hx'⟩ := Read.cons_iff.mp hx
        exact (hc e c₀ hc₀).1 Q' α τ_p τ_c β τ_f c hx'
  · intro Q α τ_p β τ_f c hx
    cases Q with
    | nil => exact hb α τ_p β τ_f c hx.nil_eq_m257I.symm
    | cons e Q' =>
        obtain ⟨c₀, hc₀, hx'⟩ := Read.cons_iff.mp hx
        exact (hc e c₀ hc₀).2 Q' α τ_p β τ_f c hx'

/-- The facts B2 needs of an End rule rewriting the node `n` into `n'`. -/
structure Value.EndNodeOk_m257I (Γ : BC.LftCtx) (n n' : Value) : Prop where
  view : TyRef_m257I Γ n'.spineView_m275B n.spineView_m275B
  head : n.IsResNode_m257I →
    n'.IsResNode_m257I ∧ TyRef_m257I Γ n'.loanView_m257I n.loanView_m257I
  act : n'.ActRealized_m257I Γ

theorem Value.actRealized_mutLoan_m257I (Γ : BC.LftCtx) (vis : Bool) (ℓ : LoanId)
    (α₀ α : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty) :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).ActRealized_m257I Γ := by
  refine .intro_children (fun e c h => ?_) (by intros; simp at *) (by intros; simp at *)
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.actRealized_deadMutBorrow_none_m257I (Γ : BC.LftCtx) (α : Option Lifetime)
    (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) :
    (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none).ActRealized_m257I Γ := by
  refine .intro_children (fun e c h => ?_) (by intros; simp at *) (by intros; simp at *)
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.actRealized_fakeMutLoan_m257I {Γ : BC.LftCtx} {v : Value} (α : Option Lifetime)
    (h : v.ActRealized_m257I Γ) : (Value.fakeMutLoan α v).ActRealized_m257I Γ := by
  refine .intro_children (fun e c hc => ?_) (by intros; simp at *) (by intros; simp at *)
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at hc
      exact hc ▸ h
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

theorem Value.actRealized_mutBorrow_m257I {Γ : BC.LftCtx} {v : Value} (ℓ : LoanId)
    (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (h : v.ActRealized_m257I Γ) : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).ActRealized_m257I Γ := by
  refine .intro_children (fun e c hc => ?_) (by intros; simp at *) (by intros; simp at *)
  cases e with
  | deref =>
      simp only [Value.childAt, Option.some.injEq] at hc
      exact hc ▸ h
  | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **B3 (i), borrow side of `mutBorrowKill`**: the dead borrow written keeps the stored view of
    the borrow; no hypothesis. -/
theorem Value.EndNodeOk_m257I.mutBorrowKill_borrow (Γ : BC.LftCtx) (D : BC.DeclCtx) (ℓ : LoanId)
    (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (v_c : Value) :
    Value.EndNodeOk_m257I Γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)
      (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) := by
  refine ⟨?_, fun h => h.elim, Value.actRealized_deadMutBorrow_none_m257I ..⟩
  simp only [Value.spineView_m275B]
  exact TyRef_m257I.cut_m275B Γ _

/-- **B3 (i), loan side of `mutBorrowKill`**: `FML(α'_l, v_f)` or the bare `v_f` written over the
    mutable loan. -/
theorem Value.EndNodeOk_m257I.mutBorrowKill_loan {Γ : BC.LftCtx} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hα : α'_l = some α_l ∨ α'_l = none)
    (hto : v_f.toBC = latestFuture τ_f τs) (hact : v_f.ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.mutLoan vis_l ℓ α₀ α_l τ_f τs)
      (if vis_l then .fakeMutLoan α'_l v_f else v_f) := by
  cases vis_l with
  | true =>
      refine ⟨?_, fun h => h.elim, Value.actRealized_fakeMutLoan_m257I _ hact⟩
      simp only [if_true, Value.spineView_m275B]
      rw [BC.LftVar.monadLift_eq_ofOpt α'_l]
      refine TyRef_m257I.mutLoan (a' := some α_l) ?_
        (TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq hto))
      rcases hα with rfl | rfl
      · exact .inl rfl
      · exact .inr (.emptyDead rfl)
  | false =>
      refine ⟨?_, fun h => h.elim, hact⟩
      simp only [Bool.false_eq_true, if_false, Value.spineView_m275B]
      exact TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq hto)

/-- **B3 (ii), `fakeMutLoan`**: the lifetime of a fake mutable loan erased. -/
theorem Value.EndNodeOk_m257I.fakeMutLoan {Γ : BC.LftCtx} {α : Option Lifetime} {v : Value}
    (hact : (Value.fakeMutLoan α v).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.fakeMutLoan α v) (.fakeMutLoan none v) := by
  refine ⟨?_, fun h => h.elim, Value.actRealized_fakeMutLoan_m257I _
    (hact.of_read (Read.fakeMutLoan rfl rfl (.base rfl rfl)))⟩
  simp only [Value.spineView_m275B]
  rw [BC.LftVar.monadLift_eq_ofOpt α, BC.LftVar.monadLift_eq_ofOpt none]
  exact TyRef_m257I.mutLoan (.inr (.emptyDead rfl)) (TyRef_m257I.refl Γ _)

/-- **B3 (ii), `mutBorrowKeep`**: the lifetime of a mutable borrow erased. -/
theorem Value.EndNodeOk_m257I.mutBorrowKeep {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hact : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
  refine ⟨?_, fun h => h.elim, Value.actRealized_mutBorrow_m257I _ _ _ _ _
    (hact.of_read (Read.derefMutBorrow rfl rfl (.base rfl rfl)))⟩
  simp only [Value.spineView_m275B]
  exact TyRef_m257I.mutBorrow (TyRef_m257I.refl Γ _)

/-- The loan written by `resBorrowActivate` (before the activated wrapper). -/
def Value.activateLoan_m257I (ℓ : LoanId) (vis : Bool) (β₀ : Lifetime) (β_l : Option Lifetime)
    (τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) : Value :=
  if vis && β_l.isNone then
    .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
  else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l

/-- The view of the loan written by `resBorrowActivate`: the exact re-check type when the
    reservation was visible, the bare future when it was hidden. -/
theorem Value.activateLoan_toBC_m257I (ℓ : LoanId) (vis : Bool) (β₀ : Lifetime)
    (β_l : Option Lifetime) (τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) :
    (Value.activateLoan_m257I ℓ vis β₀ β_l τ_f_l τ_s_l).toBC =
      if vis then .mutLoan (BC.LftVar.ofOpt β_l) (latestFuture τ_f_l τ_s_l)
      else latestFuture τ_f_l τ_s_l := by
  cases vis with
  | false => simp [Value.activateLoan_m257I, Value.toBC]
  | true =>
      cases β_l with
      | none => simp [Value.activateLoan_m257I, Value.toBC]
      | some b => simp [Value.activateLoan_m257I, Value.toBC]

/-- The spine view of the loan written by `resBorrowActivate` is its BC view (round m275B). -/
theorem Value.activateLoan_spineView_m275B (ℓ : LoanId) (vis : Bool) (β₀ : Lifetime)
    (β_l : Option Lifetime) (τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) :
    (Value.activateLoan_m257I ℓ vis β₀ β_l τ_f_l τ_s_l).spineView_m275B =
      (Value.activateLoan_m257I ℓ vis β₀ β_l τ_f_l τ_s_l).toBC := by
  cases vis with
  | false => simp [Value.activateLoan_m257I, Value.spineView_m275B, Value.toBC]
  | true =>
      cases β_l with
      | none => simp [Value.activateLoan_m257I, Value.spineView_m275B, Value.toBC]
      | some b => simp [Value.activateLoan_m257I, Value.spineView_m275B, Value.toBC]

theorem Value.activateLoan_actRealized_m257I (Γ : BC.LftCtx) (ℓ : LoanId) (vis : Bool)
    (β₀ : Lifetime) (β_l : Option Lifetime) (τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) :
    (Value.activateLoan_m257I ℓ vis β₀ β_l τ_f_l τ_s_l).ActRealized_m257I Γ := by
  unfold Value.activateLoan_m257I
  split
  · exact Value.actRealized_fakeMutLoan_m257I _ (Value.actRealized_mutLoan_m257I ..)
  · exact Value.actRealized_mutLoan_m257I ..

/-- **The fact at the NEW activated reserved loan of `resBorrowActivate`**, from its stored
    types: exact when the reservation was visible, `of_hidden` when it was hidden. -/
theorem Value.activateLoan_arlOk_m257I (Γ : BC.LftCtx) (ℓ : LoanId) (vis : Bool)
    (β₀ : Lifetime) (β_l : Option Lifetime) (τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) :
    (Value.activateLoan_m257I ℓ vis β₀ β_l τ_f_l τ_s_l).ArlOk_m257I Γ β_l
      (latestFuture τ_f_l τ_s_l) := by
  cases vis with
  | true => exact .of_eq (by rw [Value.activateLoan_toBC_m257I]; rfl)
  | false => exact .of_hidden (by rw [Value.activateLoan_toBC_m257I]; rfl)

/-- **B3 (iii), loan side of `resBorrowActivate`**; no hypothesis. -/
theorem Value.EndNodeOk_m257I.resBorrowActivate_loan (Γ : BC.LftCtx) (res_l : Bool) (ℓ : LoanId)
    (α₀ : Lifetime) (α_l : Option Lifetime) (τ_p_l : BC.Ty) (v_c : Value) (vis : Bool)
    (β₀ : Lifetime) (β_l : Option Lifetime) (τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) :
    Value.EndNodeOk_m257I Γ (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l)
      (if res_l then
        .activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (Value.activateLoan_m257I ℓ vis β₀ β_l τ_f_l τ_s_l)
        else Value.activateLoan_m257I ℓ vis β₀ β_l τ_f_l τ_s_l) := by
  cases res_l with
  | true =>
      simp only [if_true]
      refine ⟨?_, fun _ => ⟨trivial, ?_⟩, ?_⟩
      · simp only [Value.spineView_m275B]
        exact TyRef_m257I.resLoanCur (TyRef_m257I.cut_m275B Γ _)
      · simp only [Value.loanView_m257I]
        exact TyRef_m257I.refl Γ _
      · refine .intro_children (fun e c hc => ?_) ?_ (by intros; simp at *)
        · cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              exact hc ▸ Value.activateLoan_actRealized_m257I ..
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
        · intro α τ_p τ_c β τ_f c hx
          simp only [Value.activatedResLoan.injEq] at hx
          obtain ⟨-, -, -, rfl, rfl, rfl⟩ := hx
          exact Value.activateLoan_arlOk_m257I ..
  | false =>
      simp only [Bool.false_eq_true, if_false]
      refine ⟨?_, fun h => ?_, Value.activateLoan_actRealized_m257I ..⟩
      · rw [Value.activateLoan_spineView_m275B, Value.activateLoan_toBC_m257I]
        cases vis with
        | true =>
            simp only [if_true, Value.spineView_m275B]
            rw [BC.LftVar.monadLift_eq_ofOpt β_l]
            exact TyRef_m257I.refl Γ _
        | false =>
            simp only [Bool.false_eq_true, if_false, Value.spineView_m275B]
            exact TyRef_m257I.refl Γ _
      · exact h.elim

/-- **B3 (iii), borrow side of `resBorrowActivate`.** The equation needed is
    `v_p.toBC = latestFuture τ_p_b τ_s_b` (the promise sequence of the reserved borrow ends at
    the view of the value handed over): the rule provides it,
    `subtypedValSequence.toBC_latest`. `v_p.ActRealized_m257I Γ` is NOT provided by the rule. -/
theorem Value.EndNodeOk_m257I.resBorrowActivate_borrow {Γ : BC.LftCtx} {res_b : Bool}
    {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {β_b : Option Lifetime}
    {τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_b : List BC.Ty} {v_p : Value}
    (hto : v_p.toBC = latestFuture τ_p_b τ_s_b) (hact : v_p.ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b)
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) := by
  have hmb := Value.actRealized_mutBorrow_m257I (Γ := Γ) ℓ β₀ β_b τ_f_b_0 τ_f_b hact
  cases res_b with
  | true =>
      simp only [if_true]
      refine ⟨?_, fun h => h.elim, ?_⟩
      · simp only [Value.spineView_m275B]
        exact TyRef_m257I.refl Γ _
      · refine .intro_children (fun e c hc => ?_) (by intros; simp at *) ?_
        · cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              exact hc ▸ hmb
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
        · intro α τ_p β τ_f c hx
          simp only [Value.activatedResBorrow.injEq] at hx
          obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hx
          simp only [Value.ArbOk_m257I, Value.spineView_m275B]
          rw [BC.LftVar.monadLift_eq_ofOpt β_b]
          exact TyRef_m257I.mutBorrow (TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq hto))
  | false =>
      simp only [Bool.false_eq_true, if_false]
      refine ⟨?_, fun h => h.elim, hmb⟩
      simp only [Value.spineView_m275B]
      exact TyRef_m257I.mutBorrow (TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq hto))

/-! ## B4: the environment level -/

/-- `act_realized` of every binding, at a FIXED context. -/
def Env.AllActRealized_m257I (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (b : BC.Binder) (root : Value), (b, root) ∈ Ω.bindings → root.ActRealized_m257I Γ

theorem Env.actRealized_iff_all_m257I (Γ₀ : BC.LftCtx) (Ω : Env) :
    Env.ActRealized_m257I Γ₀ Ω ↔ Env.AllActRealized_m257I (Env.hctx Γ₀ Ω) Ω := Iff.rfl

theorem Env.AllActRealized_m257I.envRead {Γ : BC.LftCtx} {Ω : Env} {π : Path} {n : Value}
    (h : Env.AllActRealized_m257I Γ Ω) (hr : EnvRead Ω π n) : n.ActRealized_m257I Γ := by
  cases hr with
  | base hl hrv =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact (h b _ hb).of_read hrv

/-- **B2 at the environment level** (fixed context): the write of an End rule at ANY path — any
    binding of any frame — carries `act_realized` of every binding. -/
theorem EnvWrite.allActRealized_m257I {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {n n' : Value}
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π n' Ω') (hn : Value.EndNodeOk_m257I Γ n n')
    (h : Env.AllActRealized_m257I Γ Ω) : Env.AllActRealized_m257I Γ Ω' := by
  cases hw with
  | @base root root' hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hrv =>
          obtain rfl := Option.some.inj (hl'.symm.trans hl)
          intro b r hb
          rcases Env.mem_bindings_update Ω π.pos root' (b, r) hb with hb | ⟨rfl, -⟩
          · exact h b r hb
          · obtain ⟨b₀, hb₀⟩ := Env.mem_bindings_of_lookup hl
            exact Write.actRealized_m257I hrv hwv (h b₀ _ hb₀) hn.act hn.view hn.head

/-- The dead set of `Γ₀^Ω` grows when the hidden set of `Ω` shrinks. -/
theorem Env.hctx_dead_mono_m257I {Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (hh : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) :
    ∀ a, BC.LftDead (Env.hctx Γ₀ Ω) a → BC.LftDead (Env.hctx Γ₀ Ω') a := by
  intro a ha
  cases ha with
  | emptyDead h => exact .emptyDead h
  | @dead x h hx =>
      refine .dead h fun hx' => hx ?_
      rw [Env.hctx_live, Finset.mem_union, List.mem_toFinset] at hx' ⊢
      exact hx'.imp id (hh x)

theorem Env.AllActRealized_m257I.to_env {Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (hh : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (h : Env.AllActRealized_m257I (Env.hctx Γ₀ Ω) Ω') : Env.ActRealized_m257I Γ₀ Ω' :=
  fun b r hb => (h b r hb).mono (Env.hctx_dead_mono_m257I hh)

/-- **B4, `mutBorrowKill`.** The premises of the rule used are hypotheses (the others —
    `LftDead Γ (some α₀)`, the source read and `OuterSharedLoans` — are not needed). The paths
    `π_b`, `π_l` are ANY paths of `Ω`: bindings of any frame. -/
theorem Env.ActRealized_m257I.mutBorrowKill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    {Α_l : BC.LftSet}
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs))
    (hd : Path.Disjoint π_b π_l)
    (hα : (BC.LftLive Γ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Γ (some α_l) ∧ α'_l = none))
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁)
    (hseq : subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω')
    (hvf : v_f.ActRealized_m257I (Env.hctx Γ₀ Ω))
    (h : Env.ActRealized_m257I Γ₀ Ω) : Env.ActRealized_m257I Γ₀ Ω' := by
  have h₁ := EnvWrite.allActRealized_m257I hb hw₁
    (Value.EndNodeOk_m257I.mutBorrowKill_borrow (Env.hctx Γ₀ Ω) D ℓ α₀ α τ_p_0 τ_p v_c) h
  have hl₁ : EnvRead Ω₁ π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := (hw₁.read_disjoint hd).mpr hl
  have h₂ := EnvWrite.allActRealized_m257I hl₁ hw₂
    (Value.EndNodeOk_m257I.mutBorrowKill_loan (hα.imp (·.2) (·.2)) hseq.toBC_latest hvf) h₁
  refine h₂.to_env fun a ha => ?_
  rcases Call.EnvWrite.hidden_mem hw₂ a ha with ha | ha
  · rcases Call.EnvWrite.hidden_mem hw₁ a ha with ha | ha
    · exact ha
    · simp [Value.hidden] at ha
  · have hf : a ∈ v_f.hidden := by
      cases vis_l with
      | true => simpa [Value.hidden] using ha
      | false => simpa using ha
    rw [hseq.hidden_eq] at hf
    exact hb.hidden_subset a (by simpa [Value.hidden] using hf)

/-- **B4, `resBorrowActivate`.** The premises of the rule used are hypotheses (the others —
    `LftDead Γ (some α₀)`, the source read and `OuterSharedLoans` — are not needed; the set of
    the subtyped sequence is arbitrary). The paths `π_l`, `π_b` are ANY paths of `Ω`. -/
theorem Env.ActRealized_m257I.resBorrowActivate {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ₀ : BC.LftCtx} {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {res_l res_b vis vis' : Bool}
    {ℓ : LoanId} {α₀ α_b β₀ β'_l : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p v_b v'_b v_l v'_l v''_l : Value} {Α : BC.LftSet}
    (hl : EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
    (hb : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hd : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Γ Α Ω.loanSet v_c (τ_p_b :: τ_s_b) v_p)
    (hvb : v_b = .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
    (hvb' : v'_b = (if res_b then
      .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b v_b
      else v_b))
    (hβ : β'_l = β_l.getD β₀)
    (hvis : vis' = (vis && β_l.isSome))
    (hvl : v_l = .mutLoan vis' ℓ β₀ β'_l τ_f_l τ_s_l)
    (hvl' : v'_l = (if vis && β_l.isNone then .fakeMutLoan none v_l else v_l))
    (hvl'' : v''_l = (if res_l then
      .activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l) v'_l else v'_l))
    (hw₁ : EnvWrite Ω π_l v''_l Ω₁)
    (hw₂ : EnvWrite Ω₁ π_b v'_b Ω')
    (hvp : v_p.ActRealized_m257I (Env.hctx Γ₀ Ω))
    (h : Env.ActRealized_m257I Γ₀ Ω) : Env.ActRealized_m257I Γ₀ Ω' := by
  subst hvb hvb' hβ hvis hvl hvl' hvl''
  have h₁ := EnvWrite.allActRealized_m257I hl hw₁
    (Value.EndNodeOk_m257I.resBorrowActivate_loan (Env.hctx Γ₀ Ω) res_l ℓ α₀ α_l τ_p_l v_c vis
      β₀ β_l τ_f_l τ_s_l) h
  have hb₁ : EnvRead Ω₁ π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) :=
    (hw₁.read_disjoint hd).mpr hb
  have h₂ := EnvWrite.allActRealized_m257I hb₁ hw₂
    (Value.EndNodeOk_m257I.resBorrowActivate_borrow hseq.toBC_latest hvp) h₁
  refine h₂.to_env fun a ha => ?_
  rcases Call.EnvWrite.hidden_mem hw₂ a ha with ha | ha
  · rcases Call.EnvWrite.hidden_mem hw₁ a ha with ha | ha
    · exact ha
    · have hnil : ∀ w : Value, w.hidden = [] →
          (if res_l then
            Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l) w
            else w).hidden = [] := by
        intro w hw
        cases res_l with
        | true => simpa [Value.hidden] using hw
        | false => simpa using hw
      rw [hnil _ (by
        cases hc : (vis && β_l.isNone) with
        | true => simp [Value.hidden]
        | false => simp [Value.hidden])] at ha
      simp at ha
  · have hf : a ∈ v_p.hidden := by
      cases res_b with
      | true => simpa [Value.hidden] using ha
      | false => simpa [Value.hidden] using ha
    rw [hseq.hidden_eq] at hf
    exact hl.hidden_subset a (by simpa [Value.hidden] using hf)

end BorrowCheck.LLBCA

/-! Ported from the scratch file `M257IFrameScratch.lean` (investigator m257I). -/
/-! Scratch (investigator m257I): the stored form of `act_realized` across the steps that change
    the frames or the lifetime context only (call entry, the return's pop, fresh lifetime,
    constraint, fold / unfold contexts): the conjunct mentions no context, so only the SET of
    binding values matters; and the End rules in the stored form. -/

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- Frames / context only: every binding value of the new environment is a binding value of the
    old one (a pop, a push of already-realized values, any change of `Γ`). -/
theorem Env.ActRealized0_m257I.of_values {Ω Ω' : Env} (h : Env.ActRealized0_m257I Ω)
    (hsub : ∀ b root, (b, root) ∈ Ω'.bindings → ∃ b₀, (b₀, root) ∈ Ω.bindings) :
    Env.ActRealized0_m257I Ω' := by
  intro b root hb
  obtain ⟨b₀, hb₀⟩ := hsub b root hb
  exact h b₀ root hb₀

/-- New bindings (arguments, a returned value) that are realized themselves. -/
theorem Env.ActRealized0_m257I.of_values_or {Ω Ω' : Env} (h : Env.ActRealized0_m257I Ω)
    (hsub : ∀ b root, (b, root) ∈ Ω'.bindings →
      (∃ b₀, (b₀, root) ∈ Ω.bindings) ∨ root.ActRealized0_m257I) :
    Env.ActRealized0_m257I Ω' := by
  intro b root hb
  rcases hsub b root hb with ⟨b₀, hb₀⟩ | hr
  · exact h b₀ root hb₀
  · exact hr

/-- The stored form is the carried form in EVERY context (so the context-generic lemmas of
    `M257IEndScratch`, whose `Γ` is arbitrary, are lemmas on the stored form). -/
theorem Value.actRealized0_iff_forall_m257I (v : Value) :
    v.ActRealized0_m257I ↔ ∀ Γ : BC.LftCtx, v.ActRealized_m257I Γ := by
  constructor
  · exact fun h Γ => h.toCtx Γ
  · intro h
    refine ⟨fun Q α τ_p τ_c β τ_f c hr => ?_, fun Q α τ_p β τ_f c hr => ?_⟩
    · let Γ₀ : BC.LftCtx :=
        { live := c.spineView_m275B.lifetimes ∪ c.loanView_m257I.lifetimes, frozen := ∅,
          constraints := ∅, frozenLive := by simp, liveValid := by simp }
      have hlive : ∀ ℓ, ℓ ∈ c.spineView_m275B.lifetimes ∨ ℓ ∈ c.loanView_m257I.lifetimes →
          ¬ BC.LftDead Γ₀ (some ℓ) := by
        intro ℓ hℓ hd
        cases hd with
        | dead he hn =>
            cases he
            exact hn (Finset.mem_union.mpr hℓ)
        | emptyDead he => cases he
      rcases (h Γ₀).1 Q α τ_p τ_c β τ_f c hr with h' | ⟨hres, h'⟩
      · exact .inl (h'.to0 fun ℓ hℓ => hlive ℓ (.inl hℓ))
      · exact .inr ⟨hres, h'.to0 fun ℓ hℓ => hlive ℓ (.inr hℓ)⟩
    · let Γ₀ : BC.LftCtx :=
        { live := c.spineView_m275B.lifetimes, frozen := ∅, constraints := ∅,
          frozenLive := by simp, liveValid := by simp }
      refine ((h Γ₀).2 Q α τ_p β τ_f c hr).to0 fun ℓ hℓ hd => ?_
      cases hd with
      | dead he hn =>
          cases he
          exact hn hℓ
      | emptyDead he => cases he

/-- **An End rule in the stored form**: a single write whose node facts (`Value.EndNodeOk_m257I`)
    hold in every context keeps the stored conjunct. -/
theorem EnvWrite.actRealized0_m257I {Ω Ω' : Env} {π : Path} {n n' : Value}
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π n' Ω')
    (hn : ∀ Γ : BC.LftCtx, Value.EndNodeOk_m257I Γ n n')
    (h : Env.ActRealized0_m257I Ω) : Env.ActRealized0_m257I Ω' := by
  intro b root hb
  refine (Value.actRealized0_iff_forall_m257I root).mpr fun Γ => ?_
  have hall : Env.AllActRealized_m257I Γ Ω := fun b₀ r₀ hb₀ => (h b₀ r₀ hb₀).toCtx Γ
  exact EnvWrite.allActRealized_m257I hr hw (hn Γ) hall b root hb

/-- A `⊥` keeps no kill: it is below everything for `TyRef` (the `⊥`-wrap of any node). -/
theorem TyRef_m257I.bot (Γ : BC.LftCtx) (A τ : BC.Ty) : TyRef_m257I Γ (.bot A) τ := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩

/-- `ArlOk.of_pull` with the head condition a wrap needs: the new child is again a reservation /
    activated node whose loan view refines the old one's, OR its FULL view refines the old loan
    view (the `⊥`-wrap, the de-reservation of a direct reservation child). -/
theorem Value.ArlOk_m257I.of_pull' {Γ : BC.LftCtx} {β : Option Lifetime} {τ_f : BC.Ty}
    {w w' : Value} (h : w.ArlOk_m257I Γ β τ_f)
    (hv : TyRef_m257I Γ w'.spineView_m275B w.spineView_m275B)
    (hl : w.IsResNode_m257I →
      (w'.IsResNode_m257I ∧ TyRef_m257I Γ w'.loanView_m257I w.loanView_m257I) ∨
        TyRef_m257I Γ w'.spineView_m275B w.loanView_m257I) :
    w'.ArlOk_m257I Γ β τ_f := by
  rcases h with h | ⟨hr, h⟩
  · exact .inl (hv.trans h)
  · rcases hl hr with ⟨hr', hl'⟩ | hl'
    · exact .inr ⟨hr', hl'.trans h⟩
    · exact .inl (hl'.trans h)

/-- The `⊥`-wrap of the child of an activated reserved loan keeps the fact, whatever the child. -/
theorem Value.ArlOk_m257I.botWrap {Γ : BC.LftCtx} {β : Option Lifetime} {τ_f : BC.Ty}
    {w : Value} (τ_b : BC.Ty) (h : w.ArlOk_m257I Γ β τ_f) :
    (Value.bot (some w) τ_b).ArlOk_m257I Γ β τ_f :=
  h.of_pull' (by simpa only [Value.spineView_m275B] using TyRef_m257I.bot Γ τ_b w.spineView_m275B)
    fun _ => .inr (by simpa only [Value.spineView_m275B] using TyRef_m257I.bot Γ τ_b w.loanView_m257I)

end BorrowCheck.LLBCA

/-! Ported from the scratch file `M257IMoreScratch.lean` (investigator m257I). -/
/-! Scratch (m257I, more): F1 ARL-LIFT, F2 the remaining End rules, F3 the stored form across the
    closing `Value.EndLifetimes`, F4 the value-level switch expansion. -/

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ## F1: ARL-LIFT -/

/-- An activated node. -/
def Value.IsActNode_m257I : Value → Prop
  | .activatedResLoan .. => True
  | .activatedResBorrow .. => True
  | _ => False

/-- One step of a loan spine crossing no activated node. -/
theorem Value.LoanSpineAlong.cons_inv_m257I {v : Value} {e : PathElem} {P : PathElems}
    (h : v.LoanSpineAlong false (e :: P)) :
    ∃ c, v.childAt e = some c ∧ c.LoanSpineAlong false P ∧ ¬ v.IsActNode_m257I := by
  unfold Value.LoanSpineAlong at h
  split at h
  next heq => cases heq
  next heq =>
    cases heq
    obtain ⟨c, hc, hs⟩ := h
    exact ⟨c, hc, hs, id⟩
  next heq =>
    cases heq
    exact ⟨_, rfl, h, id⟩
  next heq =>
    cases heq
    exact ⟨_, rfl, h, id⟩
  next heq =>
    cases heq
    obtain ⟨c, hc, hs⟩ := h
    exact ⟨c, hc, hs, id⟩
  next heq =>
    cases heq
    exact ⟨_, rfl, h, id⟩
  next heq =>
    cases heq
    exact ⟨_, rfl, h, id⟩
  next heq =>
    cases heq
    exact ⟨_, rfl, h, id⟩
  next heq =>
    cases heq
    exact ⟨_, rfl, h, id⟩
  next => exact (Bool.false_ne_true h.1).elim
  next => exact (Bool.false_ne_true h.1).elim
  next => exact h.elim

/-- **F1 (generic).** `act_realized` under a write at a path crossing NO activated node: nothing
    is asked of the views (the new node's view need not refine the old one's). -/
theorem Write.actRealized_spine_m257I {Γ : BC.LftCtx} {root root' n n' : Value} {P : PathElems}
    (hr : Read root P n) (hw : Write root P n' root')
    (hroot : root.ActRealized_m257I Γ) (hn' : n'.ActRealized_m257I Γ)
    (hsp : root.LoanSpineAlong false P) : root'.ActRealized_m257I Γ := by
  induction P generalizing root root' with
  | nil =>
      obtain rfl := hw.nil_eq_tuD
      exact hn'
  | cons e S ih =>
      obtain ⟨c, c', hc, hw', rfl⟩ := hw.cons_tuD
      obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c = c₀ := Option.some.inj (hc.symm.trans hc₀)
      obtain ⟨c₁, hc₁, hsp', hna⟩ := hsp.cons_inv_m257I
      obtain rfl : c = c₁ := Option.some.inj (hc.symm.trans hc₁)
      have hc' : c'.ActRealized_m257I Γ :=
        ih hr' hw' (hroot.of_read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)) hsp'
      refine .intro_children (fun e' x hx => ?_) (fun α τ_p τ_c β τ_f x hx => ?_)
        (fun α τ_p β τ_f x hx => ?_)
      · by_cases he : e' = e
        · subst he
          rw [Value.childAt_setChildTuD_self hc] at hx
          exact Option.some.inj hx ▸ hc'
        · rw [Value.childAt_setChildTuD_ne hc he] at hx
          exact hroot.of_read (Read.cons_iff.mpr ⟨x, hx, .base rfl rfl⟩)
      · obtain ⟨rfl, -⟩ := (Value.stepOk_m257I Γ c' hc).arl α τ_p τ_c β τ_f x hx
        exact (hna trivial).elim
      · obtain ⟨rfl, -⟩ := (Value.stepOk_m257I Γ c' hc).arb α τ_p β τ_f x hx
        exact (hna trivial).elim

/-- The lifted node of ARL-LIFT is `act_realized` (any stored current `e`, any `τ_p`). -/
theorem Value.actRealized_arlLift_m257I {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value} {vis : Bool} {τs : List BC.Ty}
    (α' : Option Lifetime) (τ_p' e : BC.Ty)
    (h : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).ActRealized_m257I Γ) :
    (Value.activatedResLoan α' τ_p' e β (latestFuture τ_f τs)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)).ActRealized_m257I Γ := by
  refine .intro_children (fun e' c hc => ?_) ?_ (by intros; simp at *)
  · cases e' with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc ▸ h
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · intro α'' τ_p'' τ_c'' β'' τ_f'' c hx
    simp only [Value.activatedResLoan.injEq] at hx
    obtain ⟨-, -, -, rfl, rfl, rfl⟩ := hx
    exact Value.ArlOk_m257I.lift

/-- A shared-loan wrapper keeps `act_realized`. -/
theorem Value.actRealized_shrLoan_m257I {Γ : BC.LftCtx} {v : Value} (vis : Bool) (ℓ : LoanId)
    (α : Option Lifetime) (h : v.ActRealized_m257I Γ) :
    (Value.shrLoan vis ℓ α v).ActRealized_m257I Γ := by
  refine .intro_children (fun e c hc => ?_) (by intros; simp at *) (by intros; simp at *)
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at hc
      exact hc ▸ h
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- The shared-loan wraps of ACT-LIFT / ARL-LIFT (`Value.shrWrap_m117C`) keep `act_realized`. -/
theorem Value.actRealized_shrWrap_m257I {Γ : BC.LftCtx} :
    ∀ (L : List (LoanId × Option Lifetime)) {v : Value}, v.ActRealized_m257I Γ →
      (Value.shrWrap_m117C L v).ActRealized_m257I Γ
  | [], _, h => h
  | (ℓ, γ) :: L, _, h =>
      Value.actRealized_shrLoan_m257I true ℓ γ (Value.actRealized_shrWrap_m257I L h)

/-- **F1 (instance): ARL-LIFT** at a path `P` of a value crossing no activated node, with the
    shared-loan wraps `L` of `Subtype.arlLift_leaf_m140D` (`L = []`: the bare lifted node). -/
theorem Write.actRealized_arlLift_m257I {Γ : BC.LftCtx} {root root' : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty}
    {τs : List BC.Ty} {v_c : Value} {vis : Bool} (L : List (LoanId × Option Lifetime))
    (hr : Read root P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hw : Write root P (Value.shrWrap_m117C L (.activatedResLoan none τ_p e β
      (latestFuture τ_f τs) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))) root')
    (hroot : root.ActRealized_m257I Γ) (hsp : root.LoanSpineAlong false P) :
    root'.ActRealized_m257I Γ :=
  Write.actRealized_spine_m257I hr hw hroot
    (Value.actRealized_shrWrap_m257I L
      (Value.actRealized_arlLift_m257I none τ_p e (hroot.of_read hr))) hsp

/-- `act_realized` of an ADT value from its fields (folded or not). -/
theorem Value.actRealized_adt_m257I {Γ : BC.LftCtx} (T : String) (n : Nat) (cn : Bool)
    (hd : Option AdtHeader) (τs : List BC.Ty) {vs : List Value} (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) (h : ∀ v ∈ vs, v.ActRealized_m257I Γ) :
    (Value.adt T n cn hd τs vs ηs ζ φ).ActRealized_m257I Γ := by
  refine .intro_children (fun e c hc => ?_) (by intros; simp at *) (by intros; simp at *)
  cases e with
  | field i =>
      simp only [Value.childAt] at hc
      exact h c (List.mem_of_getElem? hc)
  | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **F1 (fold level).** A FOLDED value read at `Q` whose field `k` is rewritten into an
    `act_realized` value: the view of a folded value does not read its fields, so B2 applies at
    the fold node and the activated nodes ABOVE the fold are unaffected. -/
theorem Write.actRealized_foldField_m257I {Γ : BC.LftCtx} {root₀ root₀' : Value} {Q : PathElems}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {fld' : Value}
    (hr : Read root₀ Q (.adt T n false hd τs vs ηs ζ φ))
    (hw : Write root₀ Q (.adt T n false hd τs (vs.set k fld') ηs ζ φ) root₀')
    (hroot : root₀.ActRealized_m257I Γ) (hfld : fld'.ActRealized_m257I Γ) :
    root₀'.ActRealized_m257I Γ := by
  refine Write.actRealized_m257I hr hw hroot ?_ ?_ (fun h => h.elim)
  · refine Value.actRealized_adt_m257I T n false hd τs ηs ζ φ fun v hv => ?_
    rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
      exact hroot.of_read (hr.append (Read.cons_iff.mpr
        ⟨v, (by simpa [Value.childAt] using hi :
          (Value.adt T n false hd τs vs ηs ζ φ).childAt (.field i) = some v), .base rfl rfl⟩))
    · exact hfld
  · cases hd with
    | none =>
        simp only [Value.spineView_m275B]
        exact TyRef_m257I.refl Γ _
    | some hd =>
        obtain ⟨αs, θ₀⟩ := hd
        simp only [Value.spineView_m275B]
        exact TyRef_m257I.refl Γ _

/-- **F1 (assembled): ARL-LIFT inside a field of a folded value.** -/
theorem Write.actRealized_arlLift_fold_m257I {Γ : BC.LftCtx} {root₀ root₀' : Value}
    {Q P : PathElems} {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {fld fld' : Value} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (L : List (LoanId × Option Lifetime))
    (hrK : Read root₀ Q (.adt T n false hd τs vs ηs ζ φ)) (hk : vs[k]? = some fld)
    (hP : fld.LoanSpineAlong false P)
    (hrN : Read fld P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hwN : Write fld P (Value.shrWrap_m117C L (.activatedResLoan none τ_p e β
      (latestFuture τ_f τs_l) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))) fld')
    (hwK : Write root₀ Q (.adt T n false hd τs (vs.set k fld') ηs ζ φ) root₀')
    (hroot : root₀.ActRealized_m257I Γ) : root₀'.ActRealized_m257I Γ :=
  Write.actRealized_foldField_m257I hrK hwK hroot
    (Write.actRealized_arlLift_m257I L hrN hwN
      (hroot.of_read (hrK.append (Read.cons_iff.mpr
        ⟨fld, (by simpa [Value.childAt] using hk :
          (Value.adt T n false hd τs vs ηs ζ φ).childAt (.field k) = some fld),
          .base rfl rfl⟩))) hP)

/-! ## F3: the stored form across the closing `Value.EndLifetimes` -/

/-- The lifetimes of the loan view are lifetimes of the view. -/
theorem Value.loanView_lifetimes_m257I (w : Value) {ℓ : Lifetime}
    (h : ℓ ∈ w.loanView_m257I.lifetimes) : ℓ ∈ w.toBC.lifetimes := by
  cases w with
  | resLoan res ℓ' α₀ α τ_p v_c vis β₀ β τ_f τs =>
      cases res with
      | true =>
          simp only [Value.loanView_m257I, Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
          rw [BC.LftVar.monadLift_eq_ofOpt β]
          rcases h with h | h
          · exact .inl (.inr h)
          · exact .inr h
      | false => exact h
  | activatedResLoan α τ_p τ_c β τ_f v =>
      simp only [Value.loanView_m257I, Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rw [BC.LftVar.monadLift_eq_ofOpt β]
      rcases h with h | h
      · exact .inl (.inr h)
      · exact .inr h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact h

/-- The view of an ended value (storing no dead lifetime) has no `Ξ`-dead lifetime. -/
theorem Value.EndLifetimes.toBC_lifetimes_not_dead_m257I {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {c c' : Value} (hc : c.EndLifetimes D Ξ c') (hnone : c.noLifetimeFor Ξ) :
    ∀ ℓ ∈ c'.toBC.lifetimes, ¬ BC.LftDead Ξ (some ℓ) := by
  intro ℓ hℓ hd
  exact hd.not_live ((hc.toBC_clean hnone).noLifetimeFor_right.lifetimes_live ℓ hℓ)

/-- The spine view of an ended value (storing no dead lifetime) has no `Ξ`-dead lifetime. -/
theorem Value.EndLifetimes.spineView_lifetimes_not_dead_m275B {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {c c' : Value} (hc : c.EndLifetimes D Ξ c') (hnone : c.noLifetimeFor Ξ) :
    ∀ ℓ ∈ c'.spineView_m275B.lifetimes, ¬ BC.LftDead Ξ (some ℓ) := by
  intro ℓ hℓ hd
  exact hd.not_live ((hc.spineView_clean_m275B hnone).noLifetimeFor_right.lifetimes_live ℓ hℓ)

/-- **F3.** The stored (context-free) form of `act_realized` is kept by the closing
    `Value.EndLifetimes`, for a value storing no dead lifetime. -/
theorem Value.ActRealized0_m257I.endLifetimes {D : BC.DeclCtx} {Ξ : BC.LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') (hnone : v.noLifetimeFor Ξ) (h : v.ActRealized0_m257I) :
    v'.ActRealized0_m257I := by
  refine ((h.toCtx Ξ).endLifetimes hend hnone (fun _ ha => ha)).to0 ?_ ?_
  · intro Q α τ_p' τ_c' β τ_f' c' hread ℓ hℓ
    obtain ⟨r, hr, hrend⟩ := hend.read_right hread
    obtain ⟨τ_p, τ_c, τ_f, c, rfl, hf, hc⟩ := hrend.arl_right_inv_m257I
    have hn := Value.noLifetimeFor_read_m257I hnone hr
    simp only [Value.noLifetimeFor] at hn
    rcases hℓ with hℓ | hℓ
    · exact hc.spineView_lifetimes_not_dead_m275B hn.2.2 ℓ hℓ
    · exact hc.toBC_lifetimes_not_dead_m257I hn.2.2 ℓ (c'.loanView_lifetimes_m257I hℓ)
  · intro Q α τ_p' β τ_f' c' hread
    obtain ⟨r, hr, hrend⟩ := hend.read_right hread
    obtain ⟨τ_p, τ_f, c, rfl, hp, hf, hc⟩ := hrend.arb_right_inv_m257I
    have hn := Value.noLifetimeFor_read_m257I hnone hr
    simp only [Value.noLifetimeFor] at hn
    exact hc.spineView_lifetimes_not_dead_m275B hn.2.2

theorem List.Forall₂.exists_left_m257I {α β : Type} {R : α → β → Prop} {l : List α}
    {l' : List β} (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro b hb; cases hb
  | cons hab _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self .., hab⟩
      · obtain ⟨a, ha, hr⟩ := ih b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- **F3, environment level**: the stored conjunct across the closing `Env.EndLifetimes` of
    Reorg-EndLifetimes (premises `Ω_e.noLifetimeFor Ξ` and `Env.EndLifetimes D Ξ Ω_e Ω'`). -/
theorem Env.ActRealized0_m257I.endLifetimes {D : BC.DeclCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') (hnone : Ω.noLifetimeFor Ξ)
    (h : Env.ActRealized0_m257I Ω) : Env.ActRealized0_m257I Ω' := by
  intro b root' hb
  obtain ⟨p, hp, hpb, hpe⟩ := List.Forall₂.exists_left_m257I hend.2 (b, root') hb
  exact Value.ActRealized0_m257I.endLifetimes hpe (hnone p hp) (h p.1 p.2 hp)

/-! ## F2: the remaining End rules -/


theorem TyRef_m257I.shrBorrow (Γ : BC.LftCtx) (α α' : Option BC.LftVar) (τ τ' : BC.Ty) :
    TyRef_m257I Γ (.shrBorrow α τ) (.shrBorrow α' τ') := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, KillsLe_m257I.refl Γ []⟩

/-- `act_realized` of a non-activated node whose children are children of an `act_realized`
    node. -/
theorem Value.ActRealized_m257I.of_children_m257I {Γ : BC.LftCtx} {n n' : Value}
    (hn : n.ActRealized_m257I Γ)
    (hch : ∀ (e : PathElem) (x : Value), n'.childAt e = some x → n.childAt e = some x)
    (ha : ¬ n'.IsActNode_m257I) : n'.ActRealized_m257I Γ := by
  refine .intro_children (fun e x hx => ?_) (fun α τ_p τ_c β τ_f x hx => ?_)
    (fun α τ_p β τ_f x hx => ?_)
  · exact hn.of_read (Read.cons_iff.mpr ⟨x, hch e x hx, .base rfl rfl⟩)
  · subst hx
    exact (ha trivial).elim
  · subst hx
    exact (ha trivial).elim

/-- `act_realized` of a non-activated node all of whose children are one `act_realized`
    value. -/
theorem Value.ActRealized_m257I.of_single_child_m257I {Γ : BC.LftCtx} {n' c : Value}
    (hc : c.ActRealized_m257I Γ)
    (hch : ∀ (e : PathElem) (x : Value), n'.childAt e = some x → c = x)
    (ha : ¬ n'.IsActNode_m257I) : n'.ActRealized_m257I Γ := by
  refine .intro_children (fun e x hx => ?_) (fun α τ_p τ_c β τ_f x hx => ?_)
    (fun α τ_p β τ_f x hx => ?_)
  · exact hch e x hx ▸ hc
  · subst hx
    exact (ha trivial).elim
  · subst hx
    exact (ha trivial).elim

/-- `act_realized` of a non-activated leaf. -/
theorem Value.ActRealized_m257I.of_leaf_m257I {Γ : BC.LftCtx} {n' : Value}
    (hch : ∀ (e : PathElem) (x : Value), n'.childAt e = some x → False)
    (ha : ¬ n'.IsActNode_m257I) : n'.ActRealized_m257I Γ := by
  refine .intro_children (fun e x hx => ?_) (fun α τ_p τ_c β τ_f x hx => ?_)
    (fun α τ_p β τ_f x hx => ?_)
  · exact (hch e x hx).elim
  · subst hx
    exact (ha trivial).elim
  · subst hx
    exact (ha trivial).elim

/-- The child of a node is `act_realized`. -/
theorem Value.ActRealized_m257I.child_m257I {Γ : BC.LftCtx} {n c : Value} {e : PathElem}
    (hn : n.ActRealized_m257I Γ) (hc : n.childAt e = some c) : c.ActRealized_m257I Γ :=
  hn.of_read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- `end_Γ` of a lifetime: kept or erased. -/
theorem BC.LftCtx.endLft_some_m257I (Γ : BC.LftCtx) (β : Lifetime) :
    Γ.endLft (some β) = some β ∨ Γ.endLft (some β) = none := by
  rcases KEnd_m257I.endLft Γ (some β) with h | ⟨-, h⟩
  · exact .inl h.symm
  · exact .inr h

/-- ReorgEnd-DeadMutableBorrow. -/
theorem Value.EndNodeOk_m257I.deadMutBorrow {Γ : BC.LftCtx} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (hact : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?)
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v?) := by
  refine ⟨?_, fun h => h.elim, hact.of_children_m257I (fun e x h => ?_) id⟩
  · simp only [Value.spineView_m275B]
    exact TyRef_m257I.cut_m275B Γ _
  · cases v? with
    | none =>
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => exact h
    | some v =>
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => exact h

/-- ReorgEnd-PinnedMutableBorrow-Reset. -/
theorem Value.EndNodeOk_m257I.pinnedMutBorrowReset {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hact : (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c)
      (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v_c) := by
  refine ⟨?_, fun h => h.elim, hact.of_children_m257I (fun e x h => ?_) id⟩
  · simp only [Value.spineView_m275B]
    exact TyRef_m257I.cut_m275B Γ _
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => exact h

/-- ReorgEnd-DeadSharedBorrow. -/
theorem Value.EndNodeOk_m257I.deadShrBorrow {Γ : BC.LftCtx} {α : Option Lifetime}
    {τ₀ τ : BC.Ty} {v? : Option Value}
    (hact : (Value.deadShrBorrow α τ₀ τ v?).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.deadShrBorrow α τ₀ τ v?) (.deadShrBorrow none τ₀ τ v?) := by
  refine ⟨?_, fun h => h.elim, hact.of_children_m257I (fun e x h => ?_) id⟩
  · simp only [Value.spineView_m275B]
    exact TyRef_m257I.shrBorrow Γ _ _ _ _
  · cases v? with
    | none =>
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => exact h
    | some v =>
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => exact h

/-- ReorgEnd-SharedBorrow-Keep. -/
theorem Value.EndNodeOk_m257I.shrBorrowKeep (Γ : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
    (τ₀ : BC.Ty) (α : Option Lifetime) (τ : BC.Ty) :
    Value.EndNodeOk_m257I Γ (.shrBorrow ℓ α₀ τ₀ α τ) (.shrBorrow ℓ α₀ τ₀ none τ) := by
  refine ⟨?_, fun h => h.elim, .of_leaf_m257I (fun e x h => ?_) id⟩
  · simp only [Value.spineView_m275B]
    exact TyRef_m257I.shrBorrow Γ _ _ _ _
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

/-- ReorgEnd-SharedBorrow-Kill. -/
theorem Value.EndNodeOk_m257I.shrBorrowKill (Γ : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
    (τ₀ : BC.Ty) (α : Option Lifetime) (τ : BC.Ty) :
    Value.EndNodeOk_m257I Γ (.shrBorrow ℓ α₀ τ₀ α τ) (.deadShrBorrow none τ₀ τ none) := by
  refine ⟨?_, fun h => h.elim, .of_leaf_m257I (fun e x h => ?_) id⟩
  · simp only [Value.spineView_m275B]
    exact TyRef_m257I.shrBorrow Γ _ _ _ _
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

/-- ReorgEnd-SharedLoan. -/
theorem Value.EndNodeOk_m257I.shrLoan {Γ : BC.LftCtx} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v : Value} (hact : (Value.shrLoan vis ℓ α v).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.shrLoan vis ℓ α v) (.shrLoan vis ℓ none v) := by
  refine ⟨?_, fun h => h.elim, hact.of_children_m257I (fun e x h => ?_) id⟩
  · cases vis with
    | true =>
        simp only [Value.spineView_m275B]
        exact TyRef_m257I.shrLoan (TyRef_m257I.refl Γ _)
    | false =>
        simp only [Value.spineView_m275B]
        exact TyRef_m257I.refl Γ _
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => exact h

/-- ReorgEnd-VirtualMutableLoan. Round m275B: the spine view of a virtual mutable loan cuts its
    content (`mut_loan α ⊥`), so the written `FML(α', v_f)` keeps no more kills than it only when
    the spine view of the given-back value `v_f` keeps none in `Γ` (`hcut`: every walk of
    `v_f`'s spine view passes only lifetimes dead in `Γ`). This premise is NOT derivable from the
    rule (`reports/bc3-wB-m275.md`, the design gap of the spine view at the end of a virtual
    loan); the lemma has no caller. -/
theorem Value.EndNodeOk_m257I.virtualMutLoan {Γ : BC.LftCtx} {α₀ α : Lifetime}
    {α' : Option Lifetime} {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hα : α' = some α ∨ α' = none)
    (hcut : TyRef_m257I Γ v_f.spineView_m275B cutTy_m275B) (hact : v_f.ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.virtualMutLoan α₀ α v τ_f τs) (.fakeMutLoan α' v_f) := by
  refine ⟨?_, fun h => h.elim, Value.actRealized_fakeMutLoan_m257I _ hact⟩
  simp only [Value.spineView_m275B]
  rw [BC.LftVar.monadLift_eq_ofOpt α']
  refine TyRef_m257I.mutLoan (a' := some α) ?_ hcut
  rcases hα with rfl | rfl
  · exact .inl rfl
  · exact .inr (.emptyDead rfl)

/-- ReorgEnd-CyclicMutableBorrow-Keep. -/
theorem Value.EndNodeOk_m257I.cyclicMutBorrowKeep {Γ : BC.LftCtx} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (Α'_c : BC.LftSet) (α' : Option Lifetime)
    (hact : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
      (.cyclicMutBorrow ℓ Α'_c α' τ_p_0 τ_p τ_c_0 τ_c v_c) := by
  refine ⟨?_, fun h => h.elim, hact.of_children_m257I (fun e x h => ?_) id⟩
  · simp only [Value.spineView_m275B]
    exact TyRef_m257I.cut_m275B Γ _
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => exact h

/-- ReorgEnd-CyclicMutableLoan (and the loan side of EnlargeCyclicSets-Mutable, `α' = α`). -/
theorem Value.EndNodeOk_m257I.cyclicMutLoan {Γ : BC.LftCtx} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α α' : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (Α'_c : BC.LftSet) (hα : α' = α ∨ α' = none) :
    Value.EndNodeOk_m257I Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
      (.cyclicMutLoan vis ℓ Α'_c α' τ_f τs) := by
  refine ⟨?_, fun h => h.elim, .of_leaf_m257I (fun e x h => ?_) id⟩
  · cases vis with
    | true =>
        simp only [Value.spineView_m275B]
        rw [BC.LftVar.monadLift_eq_ofOpt α, BC.LftVar.monadLift_eq_ofOpt α']
        refine TyRef_m257I.mutLoan ?_ (TyRef_m257I.refl Γ _)
        rcases hα with rfl | rfl
        · exact .inl rfl
        · exact .inr (.emptyDead rfl)
    | false =>
        simp only [Value.spineView_m275B]
        exact TyRef_m257I.refl Γ _
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

/-- The loan rewritten inside the borrowed value by ReorgEnd-MutableBorrow-Cyclic /
    ReorgEnd-PinnedMutableBorrow-Cyclic. -/
theorem Value.EndNodeOk_m257I.mutLoanCyclic {Γ : BC.LftCtx} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (Α_c : BC.LftSet) (hα : α'_l = some α_l ∨ α'_l = none) :
    Value.EndNodeOk_m257I Γ (.mutLoan vis_l ℓ α₀ α_l τ_f τs)
      (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) := by
  refine ⟨?_, fun h => h.elim, .of_leaf_m257I (fun e x h => ?_) id⟩
  · cases vis_l with
    | true =>
        simp only [Value.spineView_m275B]
        rw [BC.LftVar.monadLift_eq_ofOpt α'_l]
        refine TyRef_m257I.mutLoan (a' := some α_l) ?_ (TyRef_m257I.refl Γ _)
        rcases hα with rfl | rfl
        · exact .inl rfl
        · exact .inr (.emptyDead rfl)
    | false =>
        simp only [Value.spineView_m275B]
        exact TyRef_m257I.refl Γ _
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

/-- ReorgEnd-MutableBorrow-Cyclic, at the borrow node (the only node the rule writes). The read
    of the loan inside the borrowed value is the rule's
    `EnvRead Ω (π_b ++ deref :: π_l) (mutLoan …)` below `EnvRead Ω π_b (mutBorrow …)`. -/
theorem Value.EndNodeOk_m257I.mutBorrowCyclic {Γ : BC.LftCtx} (D : BC.DeclCtx) {π_l : PathElems}
    {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_l : Lifetime}
    {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value}
    (hα : α'_l = some α_l ∨ α'_l = none)
    (hr : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs))
    (hw : Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c)
    (hact : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) := by
  have hn := Value.EndNodeOk_m257I.mutLoanCyclic (Γ := Γ) (vis_l := vis_l) (ℓ := ℓ) (α₀ := α₀)
    (τ_f := τ_f) (τs := τs) Α_c hα
  have hc : v_c.ActRealized_m257I Γ := hact.child_m257I (e := .deref) rfl
  have hc' : v'_c.ActRealized_m257I Γ :=
    Write.actRealized_m257I hr hw hc hn.act hn.view hn.head
  refine ⟨?_, fun h => h.elim, hc'.of_single_child_m257I (fun e x h => ?_) id⟩
  · simp only [Value.spineView_m275B]
    exact TyRef_m257I.cut_m275B Γ _
  · cases e with
    | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h
    | cycle => exact Option.some.inj h

/-- ReorgEnd-PinnedMutableBorrow-Kill, borrow side (the loan side is
    `Value.EndNodeOk_m257I.mutBorrowKill_loan`). -/
theorem Value.EndNodeOk_m257I.pinnedMutBorrowKill_borrow (Γ : BC.LftCtx) (D : BC.DeclCtx)
    (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime) (τ_p_0 τ_p τ_c : BC.Ty) (v_c : Value) :
    Value.EndNodeOk_m257I Γ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c)
      (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) := by
  refine ⟨?_, fun h => h.elim, Value.actRealized_deadMutBorrow_none_m257I ..⟩
  simp only [Value.spineView_m275B]
  exact TyRef_m257I.cut_m275B Γ _

/-- ReorgEnd-PinnedMutableBorrow-Cyclic, at the borrow node. -/
theorem Value.EndNodeOk_m257I.pinnedMutBorrowCyclic {Γ : BC.LftCtx} (D : BC.DeclCtx)
    {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_l : Lifetime}
    {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value}
    (hα : α'_l = some α_l ∨ α'_l = none)
    (hr : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs))
    (hw : Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c)
    (hact : (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c)
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) := by
  have hn := Value.EndNodeOk_m257I.mutLoanCyclic (Γ := Γ) (vis_l := vis_l) (ℓ := ℓ) (α₀ := α₀)
    (τ_f := τ_f) (τs := τs) Α_c hα
  have hc : v_c.ActRealized_m257I Γ := hact.child_m257I (e := .deref) rfl
  have hc' : v'_c.ActRealized_m257I Γ :=
    Write.actRealized_m257I hr hw hc hn.act hn.view hn.head
  refine ⟨?_, fun h => h.elim, hc'.of_single_child_m257I (fun e x h => ?_) id⟩
  · simp only [Value.spineView_m275B]
    exact TyRef_m257I.cut_m275B Γ _
  · cases e with
    | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h
    | cycle => exact Option.some.inj h

/-- ReorgEnd-CyclicMutableBorrow, borrow side. -/
theorem Value.EndNodeOk_m257I.cyclicMutBorrow_borrow (Γ : BC.LftCtx) (ℓ : LoanId)
    (Α_c : BC.LftSet) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) (v_c : Value) :
    Value.EndNodeOk_m257I Γ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) := by
  refine ⟨?_, fun h => h.elim, Value.actRealized_deadMutBorrow_none_m257I ..⟩
  simp only [Value.spineView_m275B]
  exact TyRef_m257I.cut_m275B Γ _

/-- ReorgEnd-CyclicMutableBorrow, loan side. -/
theorem Value.EndNodeOk_m257I.cyclicMutBorrow_loan {Γ : BC.LftCtx} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) (hact : v_f.ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs)
      (if vis_l then .fakeMutLoan α_l v_f else v_f) := by
  cases vis_l with
  | true =>
      refine ⟨?_, fun h => h.elim, Value.actRealized_fakeMutLoan_m257I _ hact⟩
      simp only [if_true, Value.spineView_m275B]
      exact TyRef_m257I.mutLoan' (TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq hto))
  | false =>
      refine ⟨?_, fun h => h.elim, hact⟩
      simp only [Bool.false_eq_true, if_false, Value.spineView_m275B]
      exact TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq hto)

/-- ReorgEnd-ReservedBorrow-Keep. -/
theorem Value.EndNodeOk_m257I.resBorrowKeep (Γ : BC.LftCtx) (res : Bool) (ℓ : LoanId)
    (α₀ α β₀ : Lifetime) (β : Option Lifetime) (τ_p τ_f_0 τ_f : BC.Ty) (τs : List BC.Ty) :
    Value.EndNodeOk_m257I Γ (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
      (.resBorrow res ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f) := by
  refine ⟨?_, fun h => h.elim, .of_leaf_m257I (fun e x h => ?_) id⟩
  · cases res with
    | true =>
        simp only [Value.spineView_m275B]
        exact TyRef_m257I.resBorrow (TyRef_m257I.refl Γ _)
    | false =>
        simp only [Value.spineView_m275B]
        exact TyRef_m257I.mutBorrow (TyRef_m257I.refl Γ _)
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

/-- ReorgEnd-CyclicReservedBorrow-Keep (and the borrow side of EnlargeCyclicSets-Reserved). -/
theorem Value.EndNodeOk_m257I.cyclicResBorrowKeep (Γ : BC.LftCtx) (ℓ : LoanId)
    (Α_c Α'_c : BC.LftSet) (β₀ : Lifetime) (β β' : Option Lifetime) (τ_f_0 τ_f τ_p : BC.Ty)
    (τs : List BC.Ty) :
    Value.EndNodeOk_m257I Γ (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)
      (.cyclicResBorrow ℓ Α'_c β₀ β' τ_f_0 τ_f τ_p τs) := by
  refine ⟨?_, fun h => h.elim, .of_leaf_m257I (fun e x h => ?_) id⟩
  · simp only [Value.spineView_m275B]
    exact TyRef_m257I.mutBorrow (TyRef_m257I.refl Γ _)
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

/-- ReorgEnd-ActivatedReservedBorrow: NO hypothesis on the new lifetimes (the fact at an
    activated reserved borrow does not read `β`). -/
theorem Value.EndNodeOk_m257I.activatedResBorrow {Γ : BC.LftCtx} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {v_b : Value} (α' β' : Option Lifetime)
    (hact : (Value.activatedResBorrow α τ_p β τ_f v_b).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.activatedResBorrow α τ_p β τ_f v_b)
      (.activatedResBorrow α' τ_p β' τ_f v_b) := by
  refine ⟨?_, fun h => h.elim, .intro_children (fun e x h => ?_) (by intros; simp at *) ?_⟩
  · simp only [Value.spineView_m275B]
    exact TyRef_m257I.resBorrow (TyRef_m257I.refl Γ _)
  · refine hact.child_m257I (e := e) ?_
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => exact h
  · intro α'' τ_p'' β'' τ_f'' c hx
    simp only [Value.activatedResBorrow.injEq] at hx
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hx
    exact (hact.2 [] α τ_p β τ_f v_b (.base rfl rfl)).trans
      (TyRef_m257I.mutBorrow (TyRef_m257I.refl Γ _))

/-- ReorgEnd-ReservedLoan-Keep. -/
theorem Value.EndNodeOk_m257I.resLoanKeep {Γ : BC.LftCtx} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c : Value} (α' : Option Lifetime)
    (hact : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
      (.resLoan res ℓ α₀ α' τ_p v_c vis β₀ β τ_f τs) := by
  refine ⟨?_, fun hres => ?_, hact.of_children_m257I (fun e x h => ?_) id⟩
  · cases res with
    | true =>
        simp only [Value.spineView_m275B]
        exact TyRef_m257I.resLoanCur (TyRef_m257I.refl Γ _)
    | false =>
        cases vis with
        | true =>
            simp only [Value.spineView_m275B]
            exact TyRef_m257I.refl Γ _
        | false =>
            simp only [Value.spineView_m275B]
            exact TyRef_m257I.refl Γ _
  · cases res with
    | true => exact ⟨trivial, TyRef_m257I.refl Γ _⟩
    | false => exact hres.elim
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => exact h

/-- ReorgEnd-ActivatedReservedLoan. The new future lifetime must be the old one, or `∅` with
    the old one dead IN THE CONTEXT OF THE FACT (`β' = end_Γ(β)` gives it,
    `KEnd_m257I.endLft`, when the rule's context is the fact's). -/
theorem Value.EndNodeOk_m257I.activatedResLoan {Γ : BC.LftCtx} {α β β' : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {v_l : Value} (α' : Option Lifetime) (hβ : KEnd_m257I Γ β β')
    (hact : (Value.activatedResLoan α τ_p τ_c β τ_f v_l).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.activatedResLoan α τ_p τ_c β τ_f v_l)
      (.activatedResLoan α' τ_p τ_c β' τ_f v_l) := by
  have hb : β' = β ∨ BC.LftDead Γ β' := by
    rcases hβ with h | ⟨-, h⟩
    · exact .inl h.symm
    · exact .inr (.emptyDead h)
  have hb' : β = β' ∨ BC.LftDead Γ β := hβ.imp id (·.1)
  have hstore : TyRef_m257I Γ (.mutLoan (BC.LftVar.ofOpt β) τ_f)
      (.mutLoan (BC.LftVar.ofOpt β') τ_f) := TyRef_m257I.mutLoan hb' (TyRef_m257I.refl Γ _)
  refine ⟨?_, fun _ => ⟨trivial, ?_⟩, .intro_children (fun e x h => ?_) ?_
    (by intros; simp at *)⟩
  · simp only [Value.spineView_m275B]
    rw [BC.LftVar.monadLift_eq_ofOpt β, BC.LftVar.monadLift_eq_ofOpt β']
    exact TyRef_m257I.resLoan hb (TyRef_m257I.refl Γ _) (TyRef_m257I.refl Γ _)
  · simp only [Value.loanView_m257I]
    exact TyRef_m257I.mutLoan hb (TyRef_m257I.refl Γ _)
  · refine hact.child_m257I (e := e) ?_
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => exact h
  · intro α'' τ_p'' τ_c'' β'' τ_f'' c hx
    simp only [Value.activatedResLoan.injEq] at hx
    obtain ⟨-, -, -, rfl, rfl, rfl⟩ := hx
    rcases hact.1 [] α τ_p τ_c β τ_f v_l (.base rfl rfl) with h | ⟨hr, h⟩
    · exact .inl (h.trans hstore)
    · exact .inr ⟨hr, h.trans hstore⟩

/-- ReorgEnd-CyclicReservedBorrow, loan side (and the loan side of EnlargeCyclicSets-Reserved
    is `Value.EndNodeOk_m257I.cyclicResLoanEnlarge`). -/
theorem Value.EndNodeOk_m257I.cyclicResBorrow_loan (Γ : BC.LftCtx) (vis : Bool) (ℓ : LoanId)
    (Α_c : BC.LftSet) (β₀ β : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty) (v_c : Value) :
    Value.EndNodeOk_m257I Γ (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)
      (.mutLoan vis ℓ β₀ β τ_f τs) := by
  refine ⟨?_, fun h => h.elim, Value.actRealized_mutLoan_m257I ..⟩
  cases vis with
  | true =>
      simp only [Value.spineView_m275B]
      exact TyRef_m257I.refl Γ _
  | false =>
      simp only [Value.spineView_m275B]
      exact TyRef_m257I.refl Γ _

/-- ReorgEnd-CyclicReservedBorrow, borrow side. -/
theorem Value.EndNodeOk_m257I.cyclicResBorrow_borrow {Γ : BC.LftCtx} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ : Lifetime} {β_b : Option Lifetime} {τ_b_0 τ_b τ_p : BC.Ty}
    {τs' : List BC.Ty} {v_p : Value}
    (hto : v_p.toBC = latestFuture τ_p τs') (hact : v_p.ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs')
      (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) := by
  refine ⟨?_, fun h => h.elim, Value.actRealized_mutBorrow_m257I _ _ _ _ _ hact⟩
  simp only [Value.spineView_m275B]
  exact TyRef_m257I.mutBorrow (TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq hto))

/-- ReorgEnd-CyclicReservedBorrow-MutReturn (the only node the rule writes). -/
theorem Value.EndNodeOk_m257I.cyclicResBorrowMutReturn {Γ : BC.LftCtx} {vis : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {β'_l : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value}
    (hβ : β'_l = some β_l ∨ β'_l = none)
    (hto : v_f.toBC = latestFuture τ_f τs) (hact : v_f.ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c)
      (if vis then .fakeMutLoan β'_l v_f else v_f) := by
  cases vis with
  | true =>
      refine ⟨?_, fun h => h.elim, Value.actRealized_fakeMutLoan_m257I _ hact⟩
      simp only [if_true, Value.spineView_m275B]
      rw [BC.LftVar.monadLift_eq_ofOpt β'_l]
      refine TyRef_m257I.mutLoan (a' := some β_l) ?_
        (TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq hto))
      rcases hβ with rfl | rfl
      · exact .inl rfl
      · exact .inr (.emptyDead rfl)
  | false =>
      refine ⟨?_, fun h => h.elim, hact⟩
      simp only [Bool.false_eq_true, if_false, Value.spineView_m275B]
      exact TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq hto)

/-- EnlargeCyclicSets-Reserved, loan side. -/
theorem Value.EndNodeOk_m257I.cyclicResLoanEnlarge {Γ : BC.LftCtx} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    (Α'_c : BC.LftSet)
    (hact : (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).ActRealized_m257I Γ) :
    Value.EndNodeOk_m257I Γ (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)
      (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τs v_c) := by
  refine ⟨?_, fun h => h.elim, hact.of_children_m257I (fun e x h => ?_) id⟩
  · cases vis with
    | true =>
        simp only [Value.spineView_m275B]
        exact TyRef_m257I.refl Γ _
    | false =>
        simp only [Value.spineView_m275B]
        exact TyRef_m257I.refl Γ _
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => exact h

/-! ### ReorgEnd-ReservedBorrow-Cyclic -/

/-- The borrow written inside the reservation's content by `resBorrowCyclic` (the rule's
    `v'_b`). -/
def Value.cyclicBorrow_m257I (res_b : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (α_b β₀ : Lifetime)
    (β_b : Option Lifetime) (τ_p_b τ_f_b_0 τ_f_b : BC.Ty) (τ_s_b : List BC.Ty) : Value :=
  if res_b then
    .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
      (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
  else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b

/-- The loan written by `resBorrowCyclic` before the activated wrapper (the rule's `v'_l`). -/
def Value.activateCyclicLoan_m257I (ℓ : LoanId) (Α_c : BC.LftSet) (vis : Bool) (β₀ : Lifetime)
    (β_l : Option Lifetime) (τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) (v'_c : Value) : Value :=
  if vis && β_l.isNone then
    .fakeMutLoan none
      (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
  else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c

theorem Value.activateCyclicLoan_toBC_m257I (ℓ : LoanId) (Α_c : BC.LftSet) (vis : Bool)
    (β₀ : Lifetime) (β_l : Option Lifetime) (τ_f_l : BC.Ty) (τ_s_l : List BC.Ty)
    (v'_c : Value) :
    (Value.activateCyclicLoan_m257I ℓ Α_c vis β₀ β_l τ_f_l τ_s_l v'_c).toBC =
      if vis then .mutLoan (BC.LftVar.ofOpt β_l) (latestFuture τ_f_l τ_s_l)
      else latestFuture τ_f_l τ_s_l := by
  cases vis with
  | false => simp [Value.activateCyclicLoan_m257I, Value.toBC]
  | true =>
      cases β_l with
      | none => simp [Value.activateCyclicLoan_m257I, Value.toBC]
      | some b => simp [Value.activateCyclicLoan_m257I, Value.toBC]

/-- The spine view of the loan written by `resBorrowCyclic` is its BC view (round m275B). -/
theorem Value.activateCyclicLoan_spineView_m275B (ℓ : LoanId) (Α_c : BC.LftSet) (vis : Bool)
    (β₀ : Lifetime) (β_l : Option Lifetime) (τ_f_l : BC.Ty) (τ_s_l : List BC.Ty)
    (v'_c : Value) :
    (Value.activateCyclicLoan_m257I ℓ Α_c vis β₀ β_l τ_f_l τ_s_l v'_c).spineView_m275B =
      (Value.activateCyclicLoan_m257I ℓ Α_c vis β₀ β_l τ_f_l τ_s_l v'_c).toBC := by
  cases vis with
  | false => simp [Value.activateCyclicLoan_m257I, Value.spineView_m275B, Value.toBC]
  | true =>
      cases β_l with
      | none => simp [Value.activateCyclicLoan_m257I, Value.spineView_m275B, Value.toBC]
      | some b => simp [Value.activateCyclicLoan_m257I, Value.spineView_m275B, Value.toBC]

theorem Value.actRealized_cyclicResLoan_m257I {Γ : BC.LftCtx} {v : Value} (vis : Bool)
    (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ β : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty)
    (hv : v.ActRealized_m257I Γ) :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v).ActRealized_m257I Γ := by
  refine hv.of_single_child_m257I (fun e x h => ?_) id
  cases e with
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | loan => exact Option.some.inj h

theorem Value.activateCyclicLoan_actRealized_m257I {Γ : BC.LftCtx} (ℓ : LoanId)
    (Α_c : BC.LftSet) (vis : Bool) (β₀ : Lifetime) (β_l : Option Lifetime) (τ_f_l : BC.Ty)
    (τ_s_l : List BC.Ty) {v'_c : Value} (hv : v'_c.ActRealized_m257I Γ) :
    (Value.activateCyclicLoan_m257I ℓ Α_c vis β₀ β_l τ_f_l τ_s_l v'_c).ActRealized_m257I Γ := by
  unfold Value.activateCyclicLoan_m257I
  split
  · exact Value.actRealized_fakeMutLoan_m257I _
      (Value.actRealized_cyclicResLoan_m257I _ _ _ _ _ _ _ hv)
  · exact Value.actRealized_cyclicResLoan_m257I _ _ _ _ _ _ _ hv

theorem Value.activateCyclicLoan_arlOk_m257I (Γ : BC.LftCtx) (ℓ : LoanId) (Α_c : BC.LftSet)
    (vis : Bool) (β₀ : Lifetime) (β_l : Option Lifetime) (τ_f_l : BC.Ty) (τ_s_l : List BC.Ty)
    (v'_c : Value) :
    (Value.activateCyclicLoan_m257I ℓ Α_c vis β₀ β_l τ_f_l τ_s_l v'_c).ArlOk_m257I Γ β_l
      (latestFuture τ_f_l τ_s_l) := by
  cases vis with
  | true => exact .of_eq (by rw [Value.activateCyclicLoan_toBC_m257I]; rfl)
  | false => exact .of_hidden (by rw [Value.activateCyclicLoan_toBC_m257I]; rfl)

/-- `resBorrowCyclic`, the reserved borrow rewritten INSIDE the reservation's content; no
    hypothesis (the new activated reserved borrow's child is the cyclic reserved borrow, whose
    view is exactly the stored `mut_borrow β_b τ_f_b (latest τ_p_b τ_s_b)`). -/
theorem Value.EndNodeOk_m257I.resBorrowCyclic_borrow (Γ : BC.LftCtx) (res_b : Bool) (ℓ : LoanId)
    (Α_c : BC.LftSet) (α₀ α_b β₀ : Lifetime) (β_b : Option Lifetime)
    (τ_p_b τ_f_b_0 τ_f_b : BC.Ty) (τ_s_b : List BC.Ty) :
    Value.EndNodeOk_m257I Γ (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b)
      (Value.cyclicBorrow_m257I res_b ℓ Α_c α_b β₀ β_b τ_p_b τ_f_b_0 τ_f_b τ_s_b) := by
  have hleaf : (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).ActRealized_m257I
      Γ := by
    refine .of_leaf_m257I (fun e x h => ?_) id
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  cases res_b with
  | true =>
      simp only [Value.cyclicBorrow_m257I, if_true]
      refine ⟨?_, fun h => h.elim, ?_⟩
      · simp only [Value.spineView_m275B]
        exact TyRef_m257I.refl Γ _
      · refine .intro_children (fun e c hc => ?_) (by intros; simp at *) ?_
        · cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              exact hc ▸ hleaf
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
        · intro α τ_p β τ_f c hx
          simp only [Value.activatedResBorrow.injEq] at hx
          obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hx
          simp only [Value.ArbOk_m257I, Value.spineView_m275B]
          rw [BC.LftVar.monadLift_eq_ofOpt β_b]
          exact TyRef_m257I.refl Γ _
  | false =>
      simp only [Value.cyclicBorrow_m257I, Bool.false_eq_true, if_false]
      refine ⟨?_, fun h => h.elim, hleaf⟩
      simp only [Value.spineView_m275B]
      exact TyRef_m257I.refl Γ _

/-- **ReorgEnd-ReservedBorrow-Cyclic**, at the reserved loan (the only node the rule writes);
    no hypothesis beyond the rule's read and write inside the content. -/
theorem Value.EndNodeOk_m257I.resBorrowCyclic {Γ : BC.LftCtx} {Pi_b : PathElems}
    {res_l res_b vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_b β₀ : Lifetime}
    {α_l β_b β_l : Option Lifetime} {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty}
    {τ_s_l τ_s_b : List BC.Ty} {v_c v'_c : Value}
    (hr : Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hw : Write v_c Pi_b
      (Value.cyclicBorrow_m257I res_b ℓ Α_c α_b β₀ β_b τ_p_b τ_f_b_0 τ_f_b τ_s_b) v'_c)
    (hact : (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).ActRealized_m257I
      Γ) :
    Value.EndNodeOk_m257I Γ (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l)
      (if res_l then
        .activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (Value.activateCyclicLoan_m257I ℓ Α_c vis β₀ β_l τ_f_l τ_s_l v'_c)
        else Value.activateCyclicLoan_m257I ℓ Α_c vis β₀ β_l τ_f_l τ_s_l v'_c) := by
  have hn := Value.EndNodeOk_m257I.resBorrowCyclic_borrow Γ res_b ℓ Α_c α₀ α_b β₀ β_b
    τ_p_b τ_f_b_0 τ_f_b τ_s_b
  have hc : v_c.ActRealized_m257I Γ := hact.child_m257I (e := .loan) rfl
  have hc' : v'_c.ActRealized_m257I Γ :=
    Write.actRealized_m257I hr hw hc hn.act hn.view hn.head
  have hl := Value.activateCyclicLoan_actRealized_m257I ℓ Α_c vis β₀ β_l τ_f_l τ_s_l hc'
  cases res_l with
  | true =>
      simp only [if_true]
      refine ⟨?_, fun _ => ⟨trivial, ?_⟩, ?_⟩
      · simp only [Value.spineView_m275B]
        exact TyRef_m257I.resLoanCur (TyRef_m257I.cut_m275B Γ _)
      · simp only [Value.loanView_m257I]
        exact TyRef_m257I.refl Γ _
      · refine .intro_children (fun e c hc => ?_) ?_ (by intros; simp at *)
        · cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              exact hc ▸ hl
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
        · intro α τ_p τ_c β τ_f c hx
          simp only [Value.activatedResLoan.injEq] at hx
          obtain ⟨-, -, -, rfl, rfl, rfl⟩ := hx
          exact Value.activateCyclicLoan_arlOk_m257I ..
  | false =>
      simp only [Bool.false_eq_true, if_false]
      refine ⟨?_, fun h => h.elim, hl⟩
      rw [Value.activateCyclicLoan_spineView_m275B, Value.activateCyclicLoan_toBC_m257I]
      cases vis with
      | true =>
          simp only [if_true, Value.spineView_m275B]
          rw [BC.LftVar.monadLift_eq_ofOpt β_l]
          exact TyRef_m257I.refl Γ _
      | false =>
          simp only [Bool.false_eq_true, if_false, Value.spineView_m275B]
          exact TyRef_m257I.refl Γ _

/-- The value `resBorrowCyclic` writes, in the rule's own names, is the one of
    `Value.EndNodeOk_m257I.resBorrowCyclic`. -/
theorem Value.resBorrowCyclic_written_m257I {res_l res_b vis vis' : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α_b β₀ β'_l : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v'_c v_b v'_b v_l v'_l v''_l : Value}
    (hvb : v_b = .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
    (hvb' : v'_b = (if res_b then
      .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b v_b else v_b))
    (hβ : β'_l = β_l.getD β₀) (hvis : vis' = (vis && β_l.isSome))
    (hvl : v_l = .cyclicResLoan vis' ℓ Α_c β₀ β'_l τ_f_l τ_s_l v'_c)
    (hvl' : v'_l = (if vis && β_l.isNone then .fakeMutLoan none v_l else v_l))
    (hvl'' : v''_l = (if res_l then
      .activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l) v'_l else v'_l)) :
    v'_b = Value.cyclicBorrow_m257I res_b ℓ Α_c α_b β₀ β_b τ_p_b τ_f_b_0 τ_f_b τ_s_b ∧
    v''_l = (if res_l then
        .activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (Value.activateCyclicLoan_m257I ℓ Α_c vis β₀ β_l τ_f_l τ_s_l v'_c)
        else Value.activateCyclicLoan_m257I ℓ Α_c vis β₀ β_l τ_f_l τ_s_l v'_c) := by
  subst hvb hvb' hβ hvis hvl hvl' hvl''
  exact ⟨rfl, rfl⟩

/-! ## F4: the value-level switch expansion -/

theorem Value.expandFn_eq_arl_m257I {s : SymbolicId} {b : Bool} {y : Value}
    {α β : Option Lifetime} {τ_p' τ_c' τ_f' : BC.Ty} {c' : Value}
    (hy : ∀ b' w τ_i_0 τ, y ≠ .ifThenElse s b' w τ_i_0 τ)
    (h : y.expandFn s b = .activatedResLoan α τ_p' τ_c' β τ_f' c') :
    ∃ τ_p τ_c τ_f c, y = .activatedResLoan α τ_p τ_c β τ_f c ∧
      τ_f' = τ_f.expandFn s b ∧ c' = c.expandFn s b := by
  cases y with
  | activatedResLoan α₁ τ_p τ_c β₁ τ_f c =>
      simp only [Value.expandFn, Value.activatedResLoan.injEq] at h
      obtain ⟨rfl, -, -, rfl, rfl, rfl⟩ := h
      exact ⟨τ_p, τ_c, τ_f, c, rfl, rfl, rfl⟩
  | ifThenElse s' b' w τ_i_0 τ =>
      by_cases hs : s = s'
      · subst hs
        exact (hy b' w τ_i_0 τ rfl).elim
      · simp only [Value.expandFn, hs, if_false, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some => simp only [Value.expandFn, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some => simp only [Value.expandFn, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | resLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box | adt | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expandFn_eq_arb_m257I {s : SymbolicId} {b : Bool} {y : Value}
    {α β : Option Lifetime} {τ_p' τ_f' : BC.Ty} {c' : Value}
    (hy : ∀ b' w τ_i_0 τ, y ≠ .ifThenElse s b' w τ_i_0 τ)
    (h : y.expandFn s b = .activatedResBorrow α τ_p' β τ_f' c') :
    ∃ τ_p τ_f c, y = .activatedResBorrow α τ_p β τ_f c ∧
      τ_p' = τ_p.expandFn s b ∧ τ_f' = τ_f.expandFn s b ∧ c' = c.expandFn s b := by
  cases y with
  | activatedResBorrow α₁ τ_p β₁ τ_f c =>
      simp only [Value.expandFn, Value.activatedResBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_p, τ_f, c, rfl, rfl, rfl, rfl⟩
  | ifThenElse s' b' w τ_i_0 τ =>
      by_cases hs : s = s'
      · subst hs
        exact (hy b' w τ_i_0 τ rfl).elim
      · simp only [Value.expandFn, hs, if_false, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some => simp only [Value.expandFn, reduceCtorEq] at h
  | bot opt p =>
      cases opt with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some => simp only [Value.expandFn, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | resLoan
  | activatedResLoan | cyclicResLoan | cyclicResBorrow | box | adt | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h

/-- The loan-view disjunct under an expansion: a live reservation / an activated reserved loan
    stays one (the value-level expansion keeps these nodes and expands their stored types), and
    its loan view is expanded. -/
theorem Value.loanView_expandFn_m257I (s : SymbolicId) (b : Bool) {c : Value}
    (hr : c.IsResNode_m257I) :
    (c.expandFn s b).IsResNode_m257I ∧
      (c.expandFn s b).loanView_m257I = c.loanView_m257I.expandFn s b := by
  cases c with
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      cases res with
      | true =>
          simp only [Value.expandFn]
          refine ⟨trivial, ?_⟩
          simp only [Value.loanView_m257I, BC.Ty.expandFn, latestFuture_map]
      | false => exact hr.elim
  | activatedResLoan α τ_p τ_c β τ_f v =>
      simp only [Value.expandFn]
      refine ⟨trivial, ?_⟩
      simp only [Value.loanView_m257I, BC.Ty.expandFn]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hr.elim

/-- The loan view is closed (outside the layout annotations) when the view is. -/
theorem Value.loanView_LCv_m257I {c : Value} (hr : c.IsResNode_m257I)
    (h : c.toBC.LCv []) : c.loanView_m257I.LCv [] := by
  cases c with
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      cases res with
      | true =>
          simp only [Value.toBC, BC.Ty.LCv, BC.LftVar.monadLift_eq_ofOpt] at h
          simp only [Value.loanView_m257I, BC.Ty.LCv]
          exact ⟨h.2.2.2.1, h.2.2.2.2⟩
      | false => exact hr.elim
  | activatedResLoan α τ_p τ_c β τ_f v =>
      simp only [Value.toBC, BC.Ty.LCv, BC.LftVar.monadLift_eq_ofOpt] at h
      simp only [Value.loanView_m257I, BC.Ty.LCv]
      exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hr.elim

/-- The fact at an activated reserved loan under the switch expansion: the stored future and
    the child are expanded in parallel. -/
theorem Value.ArlOk_m257I.expandFn {Γ : BC.LftCtx} {s : SymbolicId} {b : Bool}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} (hcl : c.toBC.LCv [])
    (hg : c.GuardsAgree s b) (hst : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).LCv [])
    (h : c.ArlOk_m257I Γ β τ_f) : (c.expandFn s b).ArlOk_m257I Γ β (τ_f.expandFn s b) := by
  have hstore : BC.Ty.Expand s b (.mutLoan (BC.LftVar.ofOpt β) τ_f)
      (.mutLoan (BC.LftVar.ofOpt β) (τ_f.expandFn s b)) := by
    simpa only [BC.Ty.expandFn] using BC.Ty.Expand.expandFn s b _ hst
  rcases h with h | ⟨hr, h⟩
  · refine .inl ?_
    rw [Value.spineView_expand_m275B s b c hg]
    exact TyRef_m257I.expand (BC.Ty.Expand.expandFn s b _ (Value.spineView_LCv_m275B c hcl))
      hstore h
  · obtain ⟨hr', hlv⟩ := Value.loanView_expandFn_m257I s b hr
    refine .inr ⟨hr', ?_⟩
    rw [hlv]
    exact TyRef_m257I.expand (BC.Ty.Expand.expandFn s b _ (Value.loanView_LCv_m257I hr hcl))
      hstore h

/-- **F4.** The switch expansion (the structural `Value.expandFn`, which IS an LLBCα expansion
    of a weakly well-formed value: `Value.Expand.expandFn`) keeps `act_realized`, under guard
    agreement. -/
theorem Value.ActRealized_m257I.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s : SymbolicId} {b : Bool} {v : Value} (hwf : v.WeakWellFormed D Δ)
    (hg : v.GuardsAgree s b) (h : v.ActRealized_m257I Γ) :
    (v.expandFn s b).ActRealized_m257I Γ := by
  constructor
  · intro Q α τ_p' τ_c' β τ_f' c' hread
    obtain ⟨P', y, hry, hx, hy⟩ := Read.of_expand hread
    obtain ⟨τ_p, τ_c, τ_f, c, rfl, rfl, rfl⟩ := Value.expandFn_eq_arl_m257I hy hx.symm
    have hrc : Read v (P' ++ [.loan]) c :=
      hry.append (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩)
    have hylc := BC.Ty.ClosedIn.toLCv (A := []) (hwf.read hry).toBC_closed
    simp only [Value.toBC, BC.Ty.LCv, BC.LftVar.monadLift_eq_ofOpt] at hylc
    refine (h.1 P' α τ_p τ_c β τ_f c hry).expandFn
      (BC.Ty.ClosedIn.toLCv (hwf.read hrc).toBC_closed) (fun hr => hg (hrc.append hr)) ?_
    simp only [BC.Ty.LCv]
    exact ⟨hylc.2.2.2.1, hylc.2.2.2.2⟩
  · intro Q α τ_p' β τ_f' c' hread
    obtain ⟨P', y, hry, hx, hy⟩ := Read.of_expand hread
    obtain ⟨τ_p, τ_f, c, rfl, rfl, rfl, rfl⟩ := Value.expandFn_eq_arb_m257I hy hx.symm
    have hrc : Read v (P' ++ [.loan]) c :=
      hry.append (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩)
    have hylc := BC.Ty.ClosedIn.toLCv (A := []) (hwf.read hry).toBC_closed
    simp only [Value.toBC, BC.Ty.LCv, BC.LftVar.monadLift_eq_ofOpt] at hylc
    have hst : (BC.Ty.mutBorrow (BC.LftVar.ofOpt β) τ_f τ_p).LCv [] := by
      simp only [BC.Ty.LCv]
      exact ⟨hylc.2.2.1, hylc.2.2.2, hylc.2.1⟩
    have hstore : BC.Ty.Expand s b (.mutBorrow (BC.LftVar.ofOpt β) τ_f τ_p)
        (.mutBorrow (BC.LftVar.ofOpt β) (τ_f.expandFn s b) (τ_p.expandFn s b)) := by
      simpa only [BC.Ty.expandFn] using BC.Ty.Expand.expandFn s b _ hst
    have hcg : c.GuardsAgree s b := fun hr => hg (hrc.append hr)
    simp only [Value.ArbOk_m257I]
    rw [Value.spineView_expand_m275B s b c hcg]
    exact TyRef_m257I.expand
      (BC.Ty.Expand.expandFn s b _
        (Value.spineView_LCv_m275B c (BC.Ty.ClosedIn.toLCv (hwf.read hrc).toBC_closed))) hstore
      (h.2 P' α τ_p β τ_f c hry)

/-- **F4, relational form**: a weakly well-formed `act_realized` value whose guards agree HAS an
    LLBCα expansion (`Value.Expand`) that is `act_realized` — the structural one, which is the
    one the simulation takes at Eval-Switch. -/
theorem Value.ActRealized_m257I.exists_expand {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s : SymbolicId} {b : Bool} {v : Value} (hwf : v.WeakWellFormed D Δ)
    (hg : v.GuardsAgree s b) (h : v.ActRealized_m257I Γ) :
    ∃ v', Value.Expand s b v v' ∧ v'.ActRealized_m257I Γ :=
  ⟨v.expandFn s b, Value.Expand.expandFn s b v hwf, h.expandFn hwf hg⟩

/-- **F4, environment level** (fixed context): `Env.expandFn`. -/
theorem Env.AllActRealized_m257I.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s : SymbolicId} {b : Bool} {Ω : Env} (hwf : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ)
    (hg : Ω.GuardsAgree s b) (h : Env.AllActRealized_m257I Γ Ω) :
    Env.AllActRealized_m257I Γ (Ω.expandFn s b) := by
  intro x root hx
  rw [Env.expand_bindings] at hx
  obtain ⟨p, hp, heq⟩ := List.mem_map.mp hx
  cases heq
  exact (h p.1 p.2 hp).expandFn (hwf p hp) (hg.mem hp)

end BorrowCheck.LLBCA

/-! ## Stored form: lifetime renaming (round m260A)

The renaming lemmas above in the stored, context-free form: NO hypothesis on `σ` (a collapse
included). -/

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- A renaming keeps the stored `TyRef`. -/
theorem TyRef0_m257I.substLifetimes (σ : Lifetime → Lifetime) {τ τ' : BC.Ty}
    (h : TyRef0_m257I τ τ') : TyRef0_m257I (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  TyRef0_m257I.map (fun hw => hw.substLifetimes σ) (fun hw => RWalk_m257I.of_substLifetimes σ τ hw) h

/-- A renaming keeps the stored `act_realized` of a value. -/
theorem Value.ActRealized0_m257I.substLifetimes (σ : Lifetime → Lifetime) {v : Value}
    (h : v.ActRealized0_m257I) : (v.substLifetimes σ).ActRealized0_m257I := by
  constructor
  · intro Q α' τ_p' τ_c' β' τ_f' c' hread
    obtain ⟨w₀, hr, hw⟩ := Read.substLifetimes_inv_m257I σ Q hread
    obtain ⟨α, τ_p, τ_c, β, τ_f, c, rfl, rfl, rfl, rfl⟩ := Value.substLifetimes_eq_arl_m257I hw
    have hst : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).substLifetimes σ =
        .mutLoan (BC.LftVar.ofOpt (β.map σ)) (τ_f.substLifetimes σ) := by
      simp only [BC.Ty.substLifetimes, BC.LftVar.map_rename_ofOpt]
    rcases h.1 Q α τ_p τ_c β τ_f c hr with hc | ⟨hres, hc⟩
    · refine .inl ?_
      rw [Value.spineView_substLifetimes_m275B, ← hst]
      exact hc.substLifetimes σ
    · obtain ⟨hres', hlv⟩ := Value.resNode_loanView_substLifetimes_m257I σ hres
      refine .inr ⟨hres', ?_⟩
      rw [hlv, ← hst]
      exact hc.substLifetimes σ
  · intro Q α' τ_p' β' τ_f' c' hread
    obtain ⟨w₀, hr, hw⟩ := Read.substLifetimes_inv_m257I σ Q hread
    obtain ⟨α, τ_p, β, τ_f, c, rfl, rfl, rfl, rfl, rfl⟩ := Value.substLifetimes_eq_arb_m257I hw
    have hst : (BC.Ty.mutBorrow (BC.LftVar.ofOpt β) τ_f τ_p).substLifetimes σ =
        .mutBorrow (BC.LftVar.ofOpt (β.map σ)) (τ_f.substLifetimes σ)
          (τ_p.substLifetimes σ) := by
      simp only [BC.Ty.substLifetimes, BC.LftVar.map_rename_ofOpt]
    unfold Value.ArbOk0_m257I
    rw [Value.spineView_substLifetimes_m275B, ← hst]
    exact (h.2 Q α τ_p β τ_f c hr).substLifetimes σ

end BorrowCheck.LLBCA

end
