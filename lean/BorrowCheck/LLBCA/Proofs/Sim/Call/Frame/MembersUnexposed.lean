module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveCand
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedNotExposed

/-!
# The member fact: P3-N at the member lifetimes (round m213A, port of m210C)

Port of investigator m210C's kernel-checked scratch (`reports/bc3-wC-m210.md` Checkpoints 2–3, 6,
plan round M1; `Tests/M210CStatementsScratch.lean` of tree `w4`), additive, no user yet:
- the members of the End kit's two kill-step gates (`Env.MemberA_m210C`, `Env.MemberB_m210C`) and
  m202C's buried-member fact (I-mem) `Env.MembersBuried_m210C`;
- the fact to carry, `Env.MembersUnexposed_m210C` (P3-N, `Env.TrackedUnexposed`, at the member
  lifetimes `Env.memLfts_m210C`), with `.buried` (it gives (I-mem)), `.of_tracked` (every
  family-agnostic P3-N transport is a member transport), `.giveBack`;
- its family form `Env.TrackedUnexposedR_m210C` (+ `.members`);
- the run-carried soft-slot fact `Env.SoftSlotsC_m210C` (+ `.entry`, a theorem, `.slot`) and the
  give-back transport of P3-N reading it instead of `Env.BorrowSlotsLanded_m130I`,
  `Env.TrackedUnexposed.giveBackC_m210C` (it does not read the row `softSlotFold`; it reaches the
  existing row `outerSlotRobust` through `Env.TrackedUnexposed.slotWrite`);
- the entry facts `Env.ClosedCycles.crb_offSpine_m210C` / `.cml_offSpine_m210C`,
  `Env.softSlotsEntry_m210C`, the view lemma `Env.WellFormedAndLive.view_live_m210C`, and the
  reveal lemma's reach half `Env.SimInvariant.revealedReach_notOnSpine_m210C`.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The members (copies of m202C's definitions) -/

def Env.MemberA_m210C (Γ : BC.LftCtx) (Ω : Env) (q : Path) (α₀ : Lifetime) : Prop :=
  ¬ Ω.InsideFoldedHidingChain q α₀ ∧ Ω.OutsideCurFrame q ∧ ¬ Ω.VisiblePath q ∧
    α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∈ Env.prot Γ Ω ∧ α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω

def Env.MemberB_m210C (Γ : BC.LftCtx) (Ω : Env) (q : Path) (α₀ a : Lifetime) : Prop :=
  ¬ Ω.VisiblePath q ∧ Ω.OutsideCurFrame q ∧ α₀ ∈ Ω.hidden.toFinset ∧
    α₀ ∈ Env.prot (Γ.kill {a}) Ω ∧ a ∉ Ω.hidden.toFinset ∧ a ∉ Γ.frozen

def Env.Member_m210C (Γ : BC.LftCtx) (Ω : Env) (q : Path) (α₀ a : Lifetime) : Prop :=
  Env.MemberA_m210C Γ Ω q α₀ ∨ Env.MemberB_m210C Γ Ω q α₀ a

/-- (I-mem), m202C's statement. -/
def Env.MembersBuried_m210C (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (q : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Ω.bindings[q.pos]? = some (.named x, root) →
    Read root q.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.FoldedSpineAlong q.projs →
    Env.Member_m210C Γ Ω q α₀ a → root.BelowBotD D q.projs ∨ root.InArlArbContent q.projs

/-! ### The fact to carry -/

/- Round m244B: the definitions `Env.memLfts_m210C` (the member lifetimes), `Env.famAt0_m210C`
   and `Env.MembersUnexposed_m210C` (the fact to carry, depth 0; now the stored conjunct
   `outer_unexposed`, field `Env.SimInvariant.outerUnexposed`) moved, unchanged, to
   `Environment/MembersUnexposedDef.lean`. -/

/-- The same fact, unfolded. -/
theorem Env.membersUnexposed_iff_m210C {Γ : BC.LftCtx} {Ω : Env} :
    Env.MembersUnexposed_m210C D Γ Ω ↔
      ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
        (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value), Ω.OutsideCurFrame π →
        Ω.bindings[π.pos]? = some (.named x, root) →
        Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        (α₀ ∈ Env.memLfts_m210C Γ Ω ∨ ∃ a, α = some a ∧ a ∈ Env.memLfts_m210C Γ Ω) →
        ¬ root.ExposedMB D π.projs := by
  constructor
  · intro h π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
    refine h 0 π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
    rcases htr with h₀ | ⟨a, ha, h₁⟩
    · exact .inl ⟨by simpa [Env.famAt0_m210C] using h₀, by simp⟩
    · exact .inr ⟨a, ha, by simpa [Env.famAt0_m210C] using h₁, by simp⟩
  · intro h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
    by_cases hk : k = 0
    · subst hk
      refine h π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
      rcases htr with ⟨h₀, -⟩ | ⟨a, ha, h₁, -⟩
      · exact .inl (by simpa [Env.famAt0_m210C] using h₀)
      · exact .inr ⟨a, ha, by simpa [Env.famAt0_m210C] using h₁⟩
    · rcases htr with ⟨h₀, -⟩ | ⟨a, -, h₁, -⟩
      · simp [Env.famAt0_m210C, hk] at h₀
      · simp [Env.famAt0_m210C, hk] at h₁

/-- **(I-mem) from the carried fact**: a KS-a member is tracked by its initial lifetime, a KS-b
    member by its view (which is live: `hview`, from the validity of the environment's
    lifetimes). -/
theorem Env.MembersUnexposed_m210C.buried {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.MembersUnexposed_m210C D Γ Ω)
    (hview : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → a ∈ Γ.live ∨ a ∈ Ω.hidden) :
    Env.MembersBuried_m210C D Γ Ω := by
  intro q x root ℓ α₀ a τ_p_0 τ_p w hb hr hsp hm
  by_contra hcon
  have hx : root.ExposedMB D q.projs :=
    ⟨hsp, fun hbb => hcon (.inl hbb), fun harl => hcon (.inr harl)⟩
  have ho : Ω.OutsideCurFrame q := by
    rcases hm with ⟨-, ho, -⟩ | ⟨-, ho, -⟩
    · exact ho
    · exact ho
  refine Env.membersUnexposed_iff_m210C.mp h q x root ℓ α₀ (some a) τ_p_0 τ_p w ho hb hr ?_ hx
  rcases hm with ⟨-, -, -, -, hprot, hnf⟩ | ⟨-, -, -, -, hnh, hnfz⟩
  · exact .inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hprot, hnf⟩)
  · refine .inr ⟨a, rfl, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ?_, ?_⟩⟩
    · rcases hview q ℓ α₀ a τ_p_0 τ_p w (EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩) with hl | hh
      · exact hl
      · exact absurd (List.mem_toFinset.mpr hh) hnh
    · intro hmem
      rcases Finset.mem_union.mp hmem with hf | hf
      · exact hnfz hf
      · exact hnh (Env.frz_subset_hidden Γ Ω hf)

/-- The views of a well-formed, all-valid environment are live or hidden. -/
theorem Env.WellFormedAndLive.view_live_m210C {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) (q : Path) (ℓ : LoanId) (α₀ a : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value)
    (hr : EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) : a ∈ Γ.live ∨ a ∈ Ω.hidden := by
  have hv := hwf.allLive_read_hctx hr
  simp only [Value.AllValidLifetimes] at hv
  have ha : a ∈ (Env.hctx Γ Ω).live := by
    have h1 := hv.2.1
    simpa [BC.LftValid, BC.LftLiveOpt] using h1
  exact (Env.hctx_live_mem_iff Γ Ω a).mp ha

/-! ### Attack (a′): the two rules that write a borrow at a reserved borrow's path -/

/-- **The carried fact across a give-back** (ReorgEnd-ReservedBorrow-Activate and
    ReorgEnd-CyclicReservedBorrow included): from the existing P3-N transport, which is
    family-agnostic. Premises: those of `Env.TrackedUnexposed.giveBack` (the dying hard slots and
    the soft slots of the source are landed chain-free), and the member lifetimes do not grow. -/
theorem Env.MembersUnexposed_m210C.giveBack {G Γ : BC.LftCtx} {F : Finset Lifetime} {a b : Env}
    (hg : DirectReorgEnd.GiveBack D Δ G a b) (h : Env.MembersUnexposed_m210C D Γ a)
    (hdl : Env.DyingOuterLanded D G a) (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden)
    (hsl : Env.BorrowSlotsLanded_m130I D F a) (hFG : ∀ x ∈ F, x ∈ G.live)
    (hM : Env.memLfts_m210C Γ b ⊆ Env.memLfts_m210C Γ a) (hds : Env.DyingOuterSafe_m328B D G a) :
    Env.MembersUnexposed_m210C D Γ b :=
  (Env.TrackedUnexposed.giveBack hg h hdl hG hsl hFG hds).mono
    (fun k => by
      by_cases hk : k = 0
      · simpa [Env.famAt0_m210C, hk] using hM
      · simp [Env.famAt0_m210C, hk])
    (fun _ => subset_rfl)

/-- **The soft slots at the entry of a run, kind 2**: with closed cycles, a cyclic reserved
    borrow lies in the content of its cyclic reserved loan, so on no folded spine. -/
theorem Env.ClosedCycles.crb_offSpine_m210C {Ω : Env} (hc : Ω.ClosedCycles) {i : Nat}
    {b : BC.Binder} {root : Value} {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ : Lifetime} {β_b : Option Lifetime} {τ_b_0 τ_b τ_p : BC.Ty} {τs : List BC.Ty}
    (hb : Ω.bindings[i]? = some (b, root))
    (hr : Read root P (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs)) :
    ¬ root.FoldedSpineAlong P := by
  intro hsp
  obtain ⟨π_l, vis, β, τ_f, τs', v_c, hl, hpos, hpre⟩ :=
    hc.2 (π_b := ⟨i, P⟩) (EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩)
  obtain ⟨b', root', hb', hrl⟩ := EnvRead.iff_bindings.mp hl
  have hpos' : π_l.pos = i := hpos
  rw [hpos', hb] at hb'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  obtain ⟨R, hR⟩ := hpre
  have hP : P = π_l.projs ++ (.loan :: R) := by
    have : (π_l.projs ++ [PathElem.loan]) ++ R = P := hR
    rw [← this]
    simp
  rw [hP] at hsp
  have h2 := ((Value.FoldedSpineAlong.append_iff_tuD hrl).mp hsp).2
  simp [Value.FoldedSpineAlong] at h2

/-- **The soft slots at the entry of a run, kind 1**: with closed cycles, a cyclic mutable loan
    lies in the content of its cyclic mutable borrow, so on no folded spine. -/
theorem Env.ClosedCycles.cml_offSpine_m210C {Ω : Env} (hc : Ω.ClosedCycles) {i : Nat}
    {b : BC.Binder} {root : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hb : Ω.bindings[i]? = some (b, root))
    (hr : Read root P (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ¬ root.FoldedSpineAlong P := by
  intro hsp
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hl, hpos, hpre⟩ :=
    hc.1 (π_l := ⟨i, P⟩) (EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩)
  obtain ⟨b', root', hb', hrl⟩ := EnvRead.iff_bindings.mp hl
  have hpos' : π_b.pos = i := hpos
  rw [hpos', hb] at hb'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  obtain ⟨R, hR⟩ := hpre
  have hP : P = π_b.projs ++ (.cycle :: R) := by
    have : (π_b.projs ++ [PathElem.cycle]) ++ R = P := hR
    rw [← this]
    simp
  rw [hP] at hsp
  have h2 := ((Value.FoldedSpineAlong.append_iff_tuD hrl).mp hsp).2
  simp [Value.FoldedSpineAlong] at h2

/-- **The soft slots at a state of the invariant**: with closed cycles, well-formedness and
    validity, every soft slot that is not a landing subject is landed chain-free, except a
    reserved borrow with `res = true` — which ReorgEnd-ReservedBorrow-Activate wraps in an
    activated reserved borrow (`Value.mbBuried_activatedResBorrow_m164C`, no slot fact). So the
    slot fact of the two rules of (a′) holds at the entry of an End run without the row
    `softSlotFold`. -/
theorem Env.softSlotsEntry_m210C {Γ : BC.LftCtx} {Ω : Env} {ad : Bool} {F : Finset Lifetime}
    (hc : Ω.ClosedCycles) (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) (i : Nat) (x : String)
    (root : Value) (P : PathElems) (n : Value)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hr : Read root P n)
    (hn : n.SoftSlotB_m130I F) :
    root.LandedFreeD D P ∨ ∃ (ℓ : LoanId) (α₀ α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
      (β₀ : Lifetime) (β : Option Lifetime) (τ₀ τ_f : BC.Ty),
      n = .resBorrow true ℓ α₀ α τ_p τs β₀ β τ₀ τ_f := by
  rcases hn with ⟨vis, ℓ, Α_c, α, τ_f, τs, rfl⟩ | ⟨ℓ, Α_c, β₀, β, τ₀, τ, τ_p, τs, rfl⟩ |
      ⟨res, ℓ, α₀, α, τ_p, τs, β₀, β, τ₀, τ_f, rfl, -⟩
  · exact .inl (.inl (hc.cml_offSpine_m210C hb hr))
  · exact .inl (.inl (hc.crb_offSpine_m210C hb hr))
  · cases res with
    | true => exact .inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    | false =>
        exfalso
        have hE : EnvRead Ω ⟨i, P⟩ (.resBorrow false ℓ α₀ α τ_p τs β₀ β τ₀ τ_f) :=
          EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩
        have hv := hwf.allLive_read_hctx hE
        obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead_hctx hE
        simp only [Value.AllValidLifetimes] at hv
        simp only [Value.WellFormed] at hw
        obtain ⟨-, -, -, hdead, -⟩ := hw
        have hα : BC.LftDead (Env.hctx Γ Ω) (some α) := by simpa using hdead
        cases hα with
        | dead he hn => cases he; exact hn hv.2.1
        | emptyDead he => cases he

/-! ### The reveal, for the lifetimes reached from the revealed ones -/

/-- **The reveal lemma, reach half** (twin of `Env.SimInvariant.revealedView_notOnSpine_m159D`,
    whose proof it is from the chain membership on): at a state of the invariant, let `η` be
    hidden by an unanchored fold and `root` a named binding hiding no lifetime of that fold. A
    mutable borrow of `root` whose initial lifetime `α₀` has `η` in its anchor chain (after the
    reveal of `η`: `α₀` is protected by the revealed lifetime) is on no folded spine. -/
theorem Env.SimInvariant.revealedReach_notOnSpine_m210C {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {γs : List Lifetime}
    (hf : (γs, none) ∈ Ω.folds) {η : Lifetime} (hη : η ∈ γs) {π : Path} {x : String}
    {root : Value} (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root))
    (hroot : ∀ a ∈ γs, a ∉ root.hidden) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hch : η ∈ Env.chain Ω α₀) : ¬ root.FoldedSpineAlong π.projs := by
  intro hsp
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hηh : η ∈ Ω.hidden := by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨_, hf, hη⟩
  have hnoη : ∀ z, (z, η) ∉ Ω.anchors := Env.not_anchor_target_of_fold_none hhw.1 hf hη
  have huniq : ∀ a b c : Lifetime, (a, c) ∈ Ω.anchors → (b, c) ∈ Ω.anchors → a = b :=
    fun _ _ _ ha hb' => Env.anchors_pred_unique_m159D hhw.1 ha hb'
  have hηα : Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) η α₀ :=
    Relation.TransGen.mono (fun _ _ h => h.1) _ _ (Env.mem_chain.mp hch)
  obtain ⟨c, hηc, hcα⟩ := Relation.TransGen.tail'_iff.mp hηα
  have hαh : α₀ ∈ Ω.hidden := Env.mem_hidden_of_mem_anchors hcα
  /- the backward anchor paths into `α₀` end at `η`: `α₀` is not protected -/
  have hprot : α₀ ∉ Env.prot Γ Ω := by
    intro hp
    obtain ⟨ζ₀, hζ₀, hζr⟩ := Env.mem_reach.mp hp
    have hζα : Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) ζ₀ α₀ :=
      Relation.TransGen.mono (fun _ _ h => h.1) _ _ hζr
    obtain ⟨c', hζc', hc'α⟩ := Relation.TransGen.tail'_iff.mp hζα
    obtain rfl := huniq c' c α₀ hc'α hcα
    have hζh : ζ₀ ∈ Ω.hidden := by
      rcases Relation.reflTransGen_linear_m159D huniq hηc hζc' with h | h
      · rcases Relation.ReflTransGen.cases_tail h with he | ⟨d, -, hd⟩
        · rw [he]
          exact hηh
        · exact Env.mem_hidden_of_mem_anchors hd
      · rcases Relation.ReflTransGen.cases_tail h with he | ⟨d, -, hd⟩
        · rw [← he]
          exact hηh
        · exact absurd hd (hnoη d)
    have hm : ζ₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hζh, BC.LftCtx.live_sub_lifetimes _ _ hζ₀⟩
    rw [hhw.2.1] at hm
    simp at hm
  have hEr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩
  have hblk := hinv.hiddenUnprot_blocked (held := []) (π := π) (x := x) (root := root)
    (by simpa only [Env.consAnonList_nil] using hb)
    (by simpa only [Env.consAnonList_nil] using hEr)
    (by
      simp only [Env.consAnonList_nil]
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hαh, hprot⟩)
  simp only [Env.consAnonList_nil] at hblk
  rcases hblk with hif | ⟨P₁, e, P₂, u, c₁, hP, hru, -, -, hu⟩
  · obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hproj, hrf, hη'⟩ := hif
    obtain ⟨b', root', hb', hrd⟩ := EnvRead.iff_bindings.mp hrf
    rw [hpos, hb] at hb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rw [hproj] at hsp
    have hspf : root.FoldedSpineAlong π_f.projs :=
      ((Value.FoldedSpineAlong.append_iff_tuD hrd).mp hsp).1
    /- a fold on the spine has no anchor -/
    have hζ : ζ = none :=
      (hrd.anchorsHidden hspf.bot_not_mem_tuD (hhw.2.2.2 _ _ hmem)).1
    subst hζ
    have hfold : (ηs, none) ∈ Ω.folds := by
      cases hrf with
      | base hl hrd' =>
          obtain ⟨b'', hmem'⟩ := Env.mem_bindings_of_lookup hl
          exact List.mem_flatMap.mpr ⟨_, hmem', hrd'.folds_subset _ (by simp [Value.folds])⟩
    have hno : ∀ ζ' ∈ ηs, ∀ z, (z, ζ') ∉ Ω.anchors :=
      fun ζ' hζ' z => Env.not_anchor_target_of_fold_none hhw.1 hfold hζ' z
    rcases hη' with hα | ⟨ζ', hζ', hζch⟩
    · exact hno α₀ hα c hcα
    · have hζα : Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) ζ' α₀ :=
        Relation.TransGen.mono (fun _ _ h => h.1) _ _ (Env.mem_chain.mp hζch)
      obtain ⟨c'', hζc'', hc''α⟩ := Relation.TransGen.tail'_iff.mp hζα
      obtain rfl := huniq c'' c α₀ hc''α hcα
      have hζη : ζ' = η := by
        rcases Relation.reflTransGen_linear_m159D huniq hηc hζc'' with h | h
        · rcases Relation.ReflTransGen.cases_tail h with he | ⟨d, -, hd⟩
          · exact he
          · exact absurd hd (hno ζ' hζ' d)
        · rcases Relation.ReflTransGen.cases_tail h with he | ⟨d, -, hd⟩
          · exact he.symm
          · exact absurd hd (hnoη d)
      subst hζη
      exact hroot ζ' hη (hrd.hidden_subset ζ' (by simp [Value.hidden, hζ']))
  · rw [hP] at hsp
    exact Value.FoldedSpineAlong.not_blocker_m156C
      ((Value.FoldedSpineAlong.append_iff_tuD hru).mp hsp).2 hu


/-! ### The family form, and the wrapper for the family-agnostic transports -/

/-- **P3-NR**: P3-N at the families closed under the anchor reach of `Ω`: tracked = in
    `L k ∪ reach_Ω(L k)` and not in `Φ k ∪ reach_Ω(Φ k)`. At depth `0` with `(Γ.live, Γ.frozen)`
    the tracked lifetimes are the member lifetimes. -/
def Env.TrackedUnexposedR_m210C (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  Env.TrackedUnexposed D (fun k => L k ∪ Ω.reach (L k)) (fun k => Φ k ∪ Ω.reach (Φ k)) Ω

/-- P3-NR at `(Γ.live, Γ.frozen)` at depth `0` gives the member fact. -/
theorem Env.TrackedUnexposedR_m210C.members {L Φ : Nat → Finset Lifetime} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.TrackedUnexposedR_m210C D L Φ Ω) (hL : L 0 = Γ.live)
    (hΦ : Φ 0 = Γ.frozen) : Env.MembersUnexposed_m210C D Γ Ω := by
  refine Env.TrackedUnexposed.tracked_mono h fun k a ha _ => ?_
  by_cases hk : k = 0
  · subst hk
    have ha' : a ∈ Env.memLfts_m210C Γ Ω := by simpa [Env.famAt0_m210C] using ha
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ha'
    rw [hL, hΦ]
    exact ⟨h1, h2⟩
  · simp [Env.famAt0_m210C, hk] at ha

/-- **Every family-agnostic P3-N transport is a member transport**, when the member lifetimes do
    not grow. -/
theorem Env.MembersUnexposed_m210C.of_tracked {Γ Γ' : BC.LftCtx} {a b : Env}
    (h : Env.MembersUnexposed_m210C D Γ a)
    (hstep : ∀ L Φ : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ a →
      Env.TrackedUnexposed D L Φ b)
    (hM : Env.memLfts_m210C Γ' b ⊆ Env.memLfts_m210C Γ a) :
    Env.MembersUnexposed_m210C D Γ' b :=
  (hstep _ _ h).mono
    (fun k => by
      by_cases hk : k = 0
      · simpa [Env.famAt0_m210C, hk] using hM
      · simp [Env.famAt0_m210C, hk])
    (fun _ => subset_rfl)

/-! ### The soft slots as a fact of the run, without reserved borrows `res = true` -/

/-- A soft slot that is not a landing subject and is not a live reservation: a cyclic mutable
    loan, a cyclic reserved borrow, a reserved borrow with `res = false`. -/
def Value.SoftSlotC_m210C (n : Value) : Prop :=
  (∃ (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (α : Option Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty), n = .cyclicMutLoan vis ℓ Α_c α τ_f τs) ∨
  (∃ (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime) (β : Option Lifetime) (τ₀ τ τ_p : BC.Ty)
      (τs : List BC.Ty), n = .cyclicResBorrow ℓ Α_c β₀ β τ₀ τ τ_p τs) ∨
  (∃ (ℓ : LoanId) (α₀ α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
      (β₀ : Lifetime) (β : Option Lifetime) (τ₀ τ_f : BC.Ty),
      n = .resBorrow false ℓ α₀ α τ_p τs β₀ β τ₀ τ_f)

/-- **The run-carried slot fact**: the soft slots of `Value.SoftSlotC_m210C` of the named bindings
    outside the current frame are landed chain-free. -/
def Env.SoftSlotsC_m210C (D : BC.DeclCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (n : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) → Read root P n →
    n.SoftSlotC_m210C → root.LandedFreeD D P

/-- **Its entry is a theorem**: at a state with closed cycles, well formed and valid. -/
theorem Env.SoftSlotsC_m210C.entry {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hc : Ω.ClosedCycles) (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) : Env.SoftSlotsC_m210C D Ω := by
  intro i x root P n _ hb hr hn
  have hB : n.SoftSlotB_m130I (∅ : Finset Lifetime) := by
    rcases hn with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
        ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · exact .inl ⟨_, _, _, _, _, _, rfl⟩
    · exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)
    · exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, by simp⟩)
  rcases Env.softSlotsEntry_m210C hc hwf i x root P n hb hr hB with h | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · exact h
  · rcases hn with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, h⟩
    · cases h
    · cases h
    · cases h

/-- The slot of a give-back at a soft slot. -/
theorem Env.SoftSlotsC_m210C.slot {a : Env} {π : Path} {n : Value}
    (h : Env.SoftSlotsC_m210C D a) (hl : EnvRead a π n) (hn : n.SoftSlotC_m210C) :
    ∀ k x root, Call.Env.outOffset (k + 1) a ≤ π.pos →
      a.bindings[π.pos]? = some (.named x, root) → root.LandedFreeD D π.projs := by
  intro k x root hk hb
  cases hl with
  | base hla hrl =>
      have hla' : a.lookup π.pos = some root := by simp [Env.lookup, hb]
      rw [hla'] at hla
      cases hla
      exact h π.pos x root π.projs n (le_trans (Env.curFrame_length_le_outOffset_tuD a k) hk) hb
        hrl hn

/-- An activated reserved borrow has all its mutable borrows in activated content (m164C). -/
theorem Value.mbBuried_activatedResBorrow_m210C {α : Option Lifetime} {τ_p : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} :
    (Value.activatedResBorrow α τ_p β τ_f c).MBBuried_m53A := by
  intro X ℓ' α₀ α' τ_p_0 τ_p' w hr
  cases X with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e X =>
      cases e with
      | loan => exact .inr ⟨[], X, _, rfl, .base rfl rfl, .inl ⟨_, _, _, _, _, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse =>
          exact .inl fun hs => by simp [Value.FoldedSpineAlong] at hs

/-- **P3-N across a give-back from the run-carried slot fact** (`Env.TrackedUnexposed.giveBack`
    with `Env.SoftSlotsC_m210C` in place of `Env.BorrowSlotsLanded_m130I`): the `res_b = true` arm
    of ReorgEnd-ReservedBorrow-Activate is a self-write (the new borrow is in activated content);
    its `res_b = false` arm and ReorgEnd-CyclicReservedBorrow read the slot fact. -/
theorem Env.TrackedUnexposed.giveBackC_m210C {G : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {a b : Env}
    (hg : DirectReorgEnd.GiveBack D Δ G a b)
    (hP : Env.TrackedUnexposed D L Φ a) (hdl : Env.DyingOuterLanded D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hsl : Env.SoftSlotsC_m210C D a)
    (hds : Env.DyingOuterSafe_m328B D G a) :
    Env.TrackedUnexposed D L Φ b := by
  have hleaf : ∀ {Ω₁ : Env} {π : Path} {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty},
      EnvWrite a π (.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none) Ω₁ → Env.TrackedUnexposed D L Φ Ω₁ :=
    fun hw => hP.envWrite_leaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ _ _ _ _ _ h => by cases h)
  cases hg with
  | mutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hdl.slot_tuD hG hl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim)
  | pinnedMutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hdl.slot_tuD hG hl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim)
  | virtualMutLoan hl hdead _ _ _ _ hw =>
      exact hP.slotWrite hw (hdl.slot_tuD hG hl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))
        hdead) (hds.slotDead_m328B hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) hdead)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hsl.slot hl (.inl ⟨_, _, _, _, _, _, rfl⟩))) ((hds.slot_m328B hl trivial).envWrite_m328B hw₁ hdisj hl fun h => h.elim)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hP.slotWrite hw (hdl.softSlot_m130I hG hl rfl hβ₀) (hds.slotDead_m328B hl (.inr rfl) hβ₀)
  | resBorrowCyclic _ _ _ _ _ _ _ _ hvl hv'l hv''l hw =>
      subst hvl hv'l hv''l
      exact hP.selfWrite hw
        (.ite Value.mbBuried_activatedResLoan_m53A
          (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_cyclicResLoan_m53A)
            Value.mbBuried_cyclicResLoan_m53A))
        (Value.not_holds_ite_m284A (fun h => h) (Value.not_holds_ite_m284A (fun h => h) (fun h => h)))
  | resBorrowActivate _ hb hdead hdisj _ _ _ hvb hv'b _ _ hvl hv'l hv''l hw₁ hw₂ =>
      subst hvl hv'l hv''l hv'b
      have hP₁ := hP.selfWrite hw₁
        (.ite Value.mbBuried_activatedResLoan_m53A
          (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_mutLoan_m95D)
            Value.mbBuried_mutLoan_m95D))
        (Value.not_holds_ite_m284A (fun h => h) (Value.not_holds_ite_m284A (fun h => h) (fun h => h)))
      split at hw₂
      · exact hP₁.selfWrite hw₂ Value.mbBuried_activatedResBorrow_m210C
      · rename_i hres
        have hres' := Bool.eq_false_iff.mpr hres
        subst hres'
        exact hP₁.slotWrite hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
          (hsl.slot hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))) (Value.not_holds_ite_m284A (fun h => h) (Value.not_holds_ite_m284A (fun h => h) (fun h => h))))
          (.of_not_topHolds (by rw [hvb]; exact Value.not_topHolds_m328B (fun h => h) rfl))
  | cyclicResBorrow _ hb hdisj _ _ _ hw₁ hw₂ =>
      exact (hP.selfWrite hw₁ Value.mbBuried_mutLoan_m95D).slotWrite hw₂
        (Env.slot_envWrite_tuD hw₁ hdisj (hsl.slot hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))))
        (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl))

/-- **The residual from its N-narrowed form and the body's reach-closed N carry** (round m270I; moved here from
    `UnexposedKill270.lean` in round m284A, read at the call return, `Call/ExecutionStep.lean`). -/
theorem Env.CallerLandedResidual.of_N_m270I {Γ_b : BC.LftCtx} {L F : Finset Lifetime} {Ω : Env}
    {Φ₀ : Finset Lifetime}
    (hN : Env.TrackedUnexposedR_m210C D (fun _ => L) (fun k => if k = 0 then Φ₀ else F) Ω)
    (hLh : ∀ a ∈ L, a ∉ Ω.hidden)
    (hres : Env.CallerLandedResidualN_m270I D Γ_b L F Ω) :
    Env.CallerLandedResidual_m130I D Γ_b L F Ω := by
  obtain ⟨hres₁, hres₂⟩ := hres
  refine ⟨hres₁, fun π x root ℓ α₀ α τ_p_0 τ_p w X a hout hb hr hsub hexp hs ha hcase => ?_⟩
  /- a borrow tracked at depth 1 by the carry is not exposed -/
  have hnt : ¬ ((α₀ ∈ L ∪ Ω.reach L ∧ α₀ ∉ F ∪ Ω.reach F) ∨
      ∃ b, α = some b ∧ b ∈ L ∪ Ω.reach L ∧ b ∉ F ∪ Ω.reach F) := fun htr =>
    hN 1 π x root ℓ α₀ α τ_p_0 τ_p w (by simpa using hout) (by simpa using hb) hr
      (by simpa using htr) hexp
  /- a non-hidden lifetime of `L \ F` is tracked -/
  have hreachF : ∀ c, c ∉ Ω.hidden → c ∉ F → c ∉ F ∪ Ω.reach F := fun c hc hcF hm =>
    (Finset.mem_union.mp hm).elim hcF fun h =>
      hc (List.mem_toFinset.mp (Env.reach_subset_hidden Ω F h))
  rcases hsub with hhid | htrk
  · rcases hcase with ⟨hnh, -⟩ | ⟨hah, haf⟩
    · exact absurd hhid hnh
    · exact hres₂ π x root ℓ α₀ α τ_p_0 τ_p w X a hout hb hr hhid hnt hexp hs ha hah haf
  · exfalso
    apply hnt
    rcases htrk with ⟨hL, hF⟩ | ⟨b, rfl, hL, hF⟩
    · exact .inl ⟨Finset.mem_union_left _ hL, hreachF α₀ (hLh α₀ hL) hF⟩
    · exact .inr ⟨b, rfl, Finset.mem_union_left _ hL, hreachF b (hLh b hL) hF⟩

end BorrowCheck.LLBCA

end
