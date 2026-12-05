module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbXF431
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapViaMB362
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbRes458
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.LockRet501
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbSlr506
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ArbRF519
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbActLift531

/-!
# The STUCK class of the ARB-direct row: WRAP-MB, RightForget, anchored stops (round m434B)

`reports/bc3-wB-m434.md`; predecessor `reports/bc3-wB-m431.md` (R-XF), m421C's C4 (crates SB, LL), m362B / m361I's
WRAP-MB (`Reorg/WrapViaMB362.lean`).

R-XF's dispatch `Env.SimInvariantCore.arbCurStepX_m431B` leaves (STUCK): the extended lockstep of the activated
node's stored typing reaches the subject `M` with a non-peelable image that is neither `⊥` / Dead-Right nor a
mutable-borrow type, or stops strictly above `M`. This file closes:

* the image at `M` (Subtype-MutableLoan-RightForget, or Subtype-SharedBorrow-Dead-Right): the wrap image
  `W = &∅ mut (⊥τ_p | ⊥τ_p)` types every image of a mutable borrow whose view is ANCHORED
  (`BC.SubtypeTF.wImage_m434B`: a congruence in the killed context of a RightForget premise has a dead
  region by the anchor lemma, so W passes by Dead-Right), and the borrow's forgettability is the image
  rule's premise; `M`'s view is hidden-unprotected, hence anchored;
* a stop at a forget-shaped image (`BC.SubtypeTF.ForgetShape_m434B`: m421C's ⊥-stop, crate SB, and the
  Dead-Right / RightForget-over-forget variants): WRAP-MB, the first mutable borrow below the stop wrapped by
  `W` (`Env.ExitWrapDRStepActC_m419I.of_wrapMB_m434B`);
* a stop at a mutable borrow with an anchored view (as at `M`).

The ADT-header stop (Subtype-Cons-Adt) and the source-side visible shared loan (SharedLoan-Subsumed /
-Dead-Left) are JOINTS of the lockstep since this round (`Value.JointR_m434B`, the `joint` constructor of
`Value.LockX_m431B`, followed by `Value.drInvX_m431B`).

Beyond the forget leaves, `BC.SubtypeTF.replaceWF_m434B` replaces a mutable borrow with an ANCHORED view (`M`
itself, any hidden-unprotected borrow) below a stop by `W` inside ANY trans-free typing and any forgettability of
the stop (congruences — crossed mutable borrows included —, loan-Right layers, RightForget in the killed context,
source-side loan rules, Subtype-Cons-Adt): `of_wrapReplA_m434B` wraps the FIRST anchored borrow below a
forgettable stop; the borrows crossed before it are not anchored, hence not hidden-unprotected, and need no
crossing fact.

Every stop that is not a reserved loan with a current is forgettable (`Value.stopForg_m434B`, by the head inversion
`BC.SubtypeTF.headInv_m434B`: the dead fake mutable loan and the hidden shared loan are joints too).

At the CR / HDR / IDX residue of R-XF, the crossing-free route (`Env.arbCF_m434B`) needs no DEAD-GOOD: when the
content crosses no hidden-unprotected borrow above `M`, the leaf images, the forget-shaped stops and (stored typing
hidden-free) the RightForget images and the replacement route give AWc steps.

Left (`Env.ArbCurResidueS_m434B`): (CR / HDR / IDX) ∧ (a hidden-unprotected crossing above `M`, or the crossing-free
route stuck: a congruence image at `M`, or a non-leaf image there with a hidden lifetime in the stored typing, or a
stuck stop); or (STUCK′) a stop with no joint where WRAP-MB is blocked and (RL) a reserved loan with a current lies at
or above the first anchored mutable borrow below it, or (NF) a promise of a borrow crossed before that anchored
borrow names a hidden lifetime.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m434B): **`Γ'` is `Γ` with lifetimes killed** (iterated `killOpt`, the contexts
    of nested Subtype-MutableLoan-RightForget premises). -/
inductive BC.KillExt_m434B : BC.LftCtx → BC.LftCtx → Prop
  | refl {Γ : BC.LftCtx} : BC.KillExt_m434B Γ Γ
  | step {Γ Γ' : BC.LftCtx} {α : Option Lifetime} :
      BC.KillExt_m434B Γ Γ' → BC.KillExt_m434B Γ (Γ'.killOpt α)

theorem BC.KillExt_m434B.dead {Γ Γ' : BC.LftCtx} (h : BC.KillExt_m434B Γ Γ')
    {x : Option Lifetime} (hx : BC.LftDead Γ x) : BC.LftDead Γ' x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact BC.LftDead.kill_mono _ ih

theorem BC.KillExt_m434B.le {Γ Γ' : BC.LftCtx} (h : BC.KillExt_m434B Γ Γ')
    {x y : Option Lifetime} (hl : BC.LftLe Γ' x y) : BC.LftLe Γ x y ∨ BC.LftDead Γ' x := by
  induction h with
  | refl => exact .inl hl
  | @step Γ₁ α _ ih =>
      by_cases hd : BC.LftDead (Γ₁.killOpt α) x
      · exact .inr hd
      · rcases ih (hl.kill_not_dead_inv hd) with h | h
        · exact .inl h
        · exact .inr (BC.LftDead.kill_mono α h)

/-- **The wrap image `W = &∅ mut (⊥τ | ⊥τ)` is forgettable** in every context, at every index and
    `inside` flag (Forgettable-MutableBorrow over Subtype-Refl and Forgettable-Bot). -/
theorem BC.Forgettable.wImg_m434B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (τ : BC.Ty)
    (Γ : BC.LftCtx) (Α : BC.LftSet) (ins : Bool) :
    BC.Forgettable D Δ Γ Α ins (.mutBorrow (none : Option Lifetime) (.bot τ) (.bot τ)) :=
  .mutBorrow (β := none) rfl .refl (.bot rfl)

theorem BC.Compat.wImg_m434B {D : BC.DeclCtx} {a : Option Lifetime} {τp x : BC.Ty}
    (hc : BC.Compat D τp x) :
    BC.Compat D (.mutBorrow a τp x) (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) :=
  .mutBorrow (α := a) (β := none) rfl rfl (.symm (.bot rfl .refl)) (.symm (.bot rfl hc))

/-- **The wrap image types every image of an anchored mutable borrow** (round m434B): for a
    mutable-borrow source `&a mut (τ_p | x)` whose view `a` is ANCHORED in `Γ₀` (every lifetime
    below it naming no `H`-lifetime is dead), every trans-free image `t` (naming no `H`-lifetime) in
    any context `Γ` obtained from `Γ₀` by killing lifetimes also types `W = &∅ mut (⊥τ_p | ⊥τ_p)`:
    a congruence (or reflexivity) puts the target's region below `a`, hence dead (the anchor,
    transported through the kills by `BC.KillExt_m434B.le`), so W passes by Dead-Right; Subtype-Bot
    and the Dead-Right rules take W directly; the loan-Right layers (MutableLoan-Right /
    -RightForget, SharedLoan-Right, ReservedLoan-Right, ReservedBorrow-Right) are rebuilt around the
    recursive image (RightForget in the killed context). Recursion on the target's peel size. -/
theorem BC.SubtypeTF.wImage_m434B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ₀ : BC.LftCtx} {H : Lifetime → Prop} {a : Option Lifetime} {τp x : BC.Ty}
    (hws : (BC.Ty.mutBorrow a τp x).WellFormed D Δ)
    (hanc : ∀ γ : Option Lifetime, BC.LftLe Γ₀ γ a → (∀ g, γ = some g → ¬ H g) →
      BC.LftDead Γ₀ γ) :
    ∀ (k : Nat) {Γ : BC.LftCtx} {Α : BC.LftSet} {t : BC.Ty}, BC.Ty.peelSize_m431B t < k →
      BC.KillExt_m434B Γ₀ Γ → t.WellFormed D Δ → (∀ g ∈ t.lifetimes, ¬ H g) →
      BC.SubtypeTF D Δ Γ Α (.mutBorrow a τp x) t →
      BC.SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) t
  | 0, _, _, _, hk, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, Γ, Α, t, hk, hext, hwt, hH, h => by
      have hcs : BC.Compat D (.mutBorrow a τp x) t := (h.toSubtype).toCompat hD hws
      have hcW := BC.Compat.wImg_m434B (a := a) (BC.Ty.WellFormed.mutBorrow_iff.mp hws).1
      have hWt : BC.Compat D (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) t :=
        .trans (.symm hcW) hcs
      have hdr : ∀ (β : Option Lifetime) (p q : BC.Ty), t = .mutBorrow β p q →
          BC.LftDead Γ β →
          BC.SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) t := by
        rintro β p q rfl hd
        exact .mutBorrowDeadRight rfl hd (BC.Forgettable.wImg_m434B _ _ _ _)
          (BC.Ty.WellFormed.mutBorrow_iff.mp hwt).1 hWt
      have hancΓ : ∀ β : Option Lifetime, BC.LftLe Γ β a → (∀ g, β = some g → ¬ H g) →
          BC.LftDead Γ β := by
        intro β hl hβ
        rcases hext.le hl with hl' | hd
        · exact hext.dead (hanc β hl' hβ)
        · exact hd
      have hreg : ∀ β : Option Lifetime, ∀ p q : BC.Ty, t = .mutBorrow β p q →
          ∀ g, β = some g → ¬ H g := by
        rintro β p q rfl g rfl
        exact hH g (by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
      cases h with
      | refl he =>
          subst he
          exact hdr a τp x rfl (hancΓ a .refl (hreg a τp x rfl))
      | mutBorrow h0 h1 hge _ _ _ =>
          subst h1
          simp only [BC.Ty.mutBorrow.injEq] at h0
          obtain ⟨e1, rfl, rfl⟩ := h0
          obtain rfl := BC.LftVar.ofOpt_inj_m301B e1
          exact hdr _ _ _ rfl (hancΓ _ hge (hreg _ _ _ rfl))
      | mutBorrowDeadRight h1 hd _ _ _ =>
          exact hdr _ _ _ h1 hd
      | shrBorrowDeadRight h1 hd _ _ =>
          subst h1
          exact .shrBorrowDeadRight rfl hd (BC.Forgettable.wImg_m434B _ _ _ _) hWt
      | bot h0 h1 _ hc hwb =>
          subst h0 h1
          exact .bot rfl rfl (BC.Forgettable.wImg_m434B _ _ _ _) (.trans hc hcW) hwb
      | @mutLoanRightForget _ _ _ _ α _ τ' h0 h1 hsub _ =>
          subst h0 h1
          have hpe : BC.Ty.PeelR_m431B D Δ Γ Α (.mutLoan α τ') Α τ' := .mutLoan .nil
          refine .mutLoanRightForget rfl rfl (BC.SubtypeTF.wImage_m434B hD hws hanc k
            (by simp only [BC.Ty.peelSize_m431B] at hk; omega) hext.step (hpe.wellFormed hwt)
            (fun g hg => hH g (hpe.lifetimes_sub hg)) hsub) (BC.Forgettable.wImg_m434B _ _ _ _)
      | @mutLoanRight _ _ _ _ α _ τ' h0 h1 hsub =>
          subst h0 h1
          have hpe : BC.Ty.PeelR_m431B D Δ Γ Α (.mutLoan α τ') Α τ' := .mutLoan .nil
          exact hpe.rebuild (BC.SubtypeTF.wImage_m434B hD hws hanc k
            (by simp only [BC.Ty.peelSize_m431B] at hk; omega) hext (hpe.wellFormed hwt)
            (fun g hg => hH g (hpe.lifetimes_sub hg)) hsub)
      | @shrLoanRight _ _ _ _ α _ τ' h0 h1 hsub =>
          subst h0 h1
          have hpe : BC.Ty.PeelR_m431B D Δ Γ Α (.shrLoan α τ') (insert α Α) τ' := .shrLoan .nil
          exact hpe.rebuild (BC.SubtypeTF.wImage_m434B hD hws hanc k
            (by simp only [BC.Ty.peelSize_m431B] at hk; omega) hext (hpe.wellFormed hwt)
            (fun g hg => hH g (hpe.lifetimes_sub hg)) hsub)
      | @resLoanRight _ _ _ _ _ β _ _ τ_f h1 hdd hc1 hc2 hsub hw1 hw2 =>
          subst h1
          have hpe := BC.Ty.PeelR_m431B.resLoan (D := D) (Δ := Δ) (Α := Α)
            (u' := .mutLoan β τ_f) hdd hc1 hc2 hw1 hw2 .nil
          exact hpe.rebuild (BC.SubtypeTF.wImage_m434B hD hws hanc k
            (by simp only [BC.Ty.peelSize_m431B] at hk ⊢; omega) hext (hpe.wellFormed hwt)
            (fun g hg => hH g (hpe.lifetimes_sub hg)) hsub)
      | @resBorrowRight _ _ _ _ α β τ_p' τ_f h1 hsub hw =>
          subst h1
          have hpe := BC.Ty.PeelR_m431B.resBorrow (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) (α := α)
            (u' := .mutBorrow β τ_f τ_p') hw .nil
          exact hpe.rebuild (BC.SubtypeTF.wImage_m434B hD hws hanc k
            (by simp only [BC.Ty.peelSize_m431B] at hk ⊢; omega) hext (hpe.wellFormed hwt)
            (fun g hg => hH g (hpe.lifetimes_sub hg)) hsub)
      | _ => simp_all

/-- **A non-peelable image of a mutable borrow that is not a mutable-borrow type carries the
    borrow's forgettability** (the premise of Subtype-Bot, Subtype-SharedBorrow-Dead-Right or
    Subtype-MutableLoan-RightForget; the loan-Right peels are excluded by `BC.Ty.NoPeel_m431B`). -/
theorem BC.SubtypeTF.topForg_m434B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a : Option Lifetime} {τp x u : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow a τp x) u)
    (hnp : BC.Ty.NoPeel_m431B D Δ Γ Α (.mutBorrow a τp x) u)
    (hu : ¬ ∃ (γ : Option Lifetime) (P C : BC.Ty), u = .mutBorrow γ P C) :
    ∃ (Α' : BC.LftSet) (ins : Bool), BC.Forgettable D Δ Γ Α' ins (.mutBorrow a τp x) := by
  cases h with
  | refl he => exact absurd ⟨a, τp, x, he.symm⟩ hu
  | mutBorrow _ h1 _ _ _ _ => exact absurd ⟨_, _, _, h1⟩ hu
  | mutBorrowDeadRight h1 _ _ _ _ => exact absurd ⟨_, _, _, h1⟩ hu
  | shrBorrowDeadRight _ _ hf _ => exact ⟨_, _, hf⟩
  | bot h0 _ hf _ _ =>
      subst h0
      exact ⟨_, _, hf⟩
  | mutLoanRightForget h0 _ _ hf =>
      subst h0
      exact ⟨_, _, hf⟩
  | mutLoanRight h0 h1 hsub =>
      subst h0
      exact absurd hsub (hnp.1 _ _ h1)
  | shrLoanRight h0 h1 hsub =>
      subst h0
      exact absurd hsub (hnp.2.1 _ _ h1)
  | resLoanRight h1 hdd hc1 hc2 hsub hw1 hw2 =>
      exact absurd ⟨hdd, hc1, hc2, hw1, hw2, hsub⟩ (hnp.2.2.1 _ _ _ _ _ h1)
  | resBorrowRight h1 hsub hw => exact absurd ⟨hw, hsub⟩ (hnp.2.2.2 _ _ _ _ h1)
  | _ => simp_all

/-- Proof-only (round m434B): **the promises of the mutable borrows crossed by the path `Pm` of
    `σ` name no `H`-lifetime** (they become targets when a crossed borrow's forgettability is
    re-checked). -/
def BC.Ty.PromOK_m434B (H : Lifetime → Prop) (σ : BC.Ty) (Pm : BC.PathElems) : Prop :=
  ∀ (R₁ R₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
    Pm = R₁ ++ .deref :: R₂ → BC.Ty.LoanAtFP σ R₁ (.mutBorrow b p c) → ∀ g ∈ p.lifetimes, ¬ H g

/-- Proof-only (round m434B): **the subtyping half of the replacement of `C` by `W` at `Pm`**: every
    trans-free typing of the source (in a kill extension of `Γ₀`, any index, a well-formed target
    naming no `H`-lifetime) types the replaced source. -/
def BC.ReplW_m434B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₀ : BC.LftCtx) (H : Lifetime → Prop)
    (C : BC.Ty) (W : BC.Ty) (Pm : BC.PathElems) : Prop :=
  ∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {σ t σ' : BC.Ty}, BC.KillExt_m434B Γ₀ Γ →
    σ.WellFormed D Δ → t.WellFormed D Δ → (∀ g ∈ t.lifetimes, ¬ H g) →
    BC.Ty.LoanReplaceFP σ Pm C W σ' → BC.Ty.PromOK_m434B H σ Pm →
    BC.SubtypeTF D Δ Γ Α σ t → BC.SubtypeTF D Δ Γ Α σ' t

/-- Proof-only (round m434B): **the forgettability half of the replacement of `C` by `W` at
    `Pm`**. -/
def BC.ReplF_m434B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₀ : BC.LftCtx) (H : Lifetime → Prop)
    (C : BC.Ty) (W : BC.Ty) (Pm : BC.PathElems) : Prop :=
  ∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {ins : Bool} {σ σ' : BC.Ty}, BC.KillExt_m434B Γ₀ Γ →
    σ.WellFormed D Δ → BC.Ty.LoanReplaceFP σ Pm C W σ' → BC.Ty.PromOK_m434B H σ Pm →
    BC.Forgettable D Δ Γ Α ins σ → BC.Forgettable D Δ Γ Α ins σ'

/-- **Forgettability survives the replacement** (round m434B), at a path of a given length, from
    both halves at shorter paths: the structural forgettability rules are rebuilt around the
    replaced child (`ForgetHead`); at a crossed mutable borrow the kill-step `content ≤ promise` is
    re-checked by the subtyping half (the promise names no hidden lifetime: `PromOK`). -/
theorem BC.Forgettable.replaceF_aux_m434B {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ₀ : BC.LftCtx} {H : Lifetime → Prop} {a : Option Lifetime} {τp x : BC.Ty}
    (Pm : BC.PathElems)
    (IHW : ∀ Pm' : BC.PathElems, Pm'.length < Pm.length →
      BC.ReplW_m434B D Δ Γ₀ H (.mutBorrow a τp x)
        (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm')
    (IHF : ∀ Pm' : BC.PathElems, Pm'.length < Pm.length →
      BC.ReplF_m434B D Δ Γ₀ H (.mutBorrow a τp x)
        (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm') :
    BC.ReplF_m434B D Δ Γ₀ H (.mutBorrow a τp x)
      (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm := by
  intro Γ Α ins σ σ' hext hwσ hrep hP hf
  cases Pm with
  | nil =>
      cases hrep
      exact BC.Forgettable.wImg_m434B _ _ _ _
  | cons e Pm' =>
  have hIHW : BC.ReplW_m434B D Δ Γ₀ H (.mutBorrow a τp x)
      (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm' := IHW Pm' (by simp)
  have hIHF : BC.ReplF_m434B D Δ Γ₀ H (.mutBorrow a τp x)
      (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm' := IHF Pm' (by simp)
  have hh := hf.forgetHead hD hwσ
  cases hrep with
  | @box τ τ' _ _ _ hr' =>
      simp only [BC.ForgetHead] at hh
      exact .box rfl (hIHF hext (BC.Ty.WellFormed.box_iff.mp hwσ) hr'
        (fun R₁ R₂ b p c hR hL => hP (.deref :: R₁) R₂ b p c (by simp [hR]) (.box hL)) hh)
  | @tuple τs i τ τ' _ _ _ hget hr' =>
      simp only [BC.ForgetHead] at hh
      refine .tuple rfl fun j hj => ?_
      have hj' : j < τs.length := by simpa using hj
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_set_self]
        have hmem : τ ∈ τs := List.mem_of_getElem? hget
        exact hIHF hext (BC.Ty.WellFormed.tuple_iff.mp hwσ _ hmem) hr'
          (fun R₁ R₂ b p c hR hL => hP (.field j :: R₁) R₂ b p c (by simp [hR]) (.tuple hget hL))
          (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact hh _ (List.getElem_mem hj')
  | @cons T n τs υs k υ υ' _ _ _ hget hr' =>
      simp only [BC.ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hT, hlenτ, hn, hlenυ, -⟩, hυwf⟩ := BC.Ty.WellFormed.cons_iff.mp hwσ
      refine .cons rfl hT hlenτ hn (by simpa [BC.TypeDecl.length_fieldTypes] using hlenυ.symm)
        fun j hj => ?_
      have hj' : j < υs.length := by simpa using hj
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        have hmem : υ ∈ υs := List.mem_of_getElem? hget
        exact hIHF hext (hυwf _ hmem) hr'
          (fun R₁ R₂ b p c hR hL => hP (.field j :: R₁) R₂ b p c (by simp [hR]) (.cons hget hL))
          (hh _ hmem)
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hh _ (List.getElem_mem hj')
  | @mutBorrow β p c c' _ _ _ hr' =>
      simp only [BC.ForgetHead] at hh
      obtain ⟨hsub, hfc⟩ := hh
      obtain ⟨hpc, hwp, hwc, hcl⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwσ
      have hβ : BC.LftVar.ofOpt (BC.LftVar.toFree? β) = β := BC.LftVar.ofOpt_toFree?_of_closed hcl
      have hPc : BC.Ty.PromOK_m434B H c Pm' := fun R₁ R₂ b p' c₀ hR hL =>
        hP (.deref :: R₁) R₂ b p' c₀ (by simp [hR]) (.mutBorrow hL)
      have hsub' := hIHW (Γ := Γ.killOpt (BC.LftVar.toFree? β)) (Α := ∅) hext.step hwc hwp
        (hP [] Pm' β p c rfl .nil) hr' hPc (BC.Subtype.toTransFree hD hwc hsub)
      exact .mutBorrow (β := BC.LftVar.toFree? β)
        (by simp only [BC.LftVar.monadLift_eq_ofOpt, hβ]) hsub'.toSubtype
        (hIHF hext hwc hr' hPc hfc)
  | @mutLoan α τ τ' _ _ _ hr' =>
      simp only [BC.ForgetHead] at hh
      have hc := BC.Ty.WellFormed.mutLoan_iff.mp hwσ
      exact .mutLoan (β := BC.LftVar.toFree? α)
        (by simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_toFree?_of_closed hc.2])
        (hIHF hext hc.1 hr' (fun R₁ R₂ b p c hR hL => hP (.loan :: R₁) R₂ b p c (by simp [hR])
          (.mutLoan hL)) hh.2.1) hh.1
  | @shrLoan α τ τ' _ _ _ hr' =>
      simp only [BC.ForgetHead] at hh
      have hc := BC.Ty.WellFormed.shrLoan_iff.mp hwσ
      exact .shrLoan (β := BC.LftVar.toFree? α)
        (by simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_toFree?_of_closed hc.2])
        (hIHF hext hc.1 hr' (fun R₁ R₂ b p c hR hL => hP (.loan :: R₁) R₂ b p c (by simp [hR])
          (.shrLoan hL)) (by
            have e : Α ∪ {BC.LftVar.toFree? α} = insert (BC.LftVar.toFree? α) Α := by
              ext x; simp [or_comm]
            rw [e]; exact hh.2.1)) hh.1
  | ite0 hr' =>
      simp only [BC.ForgetHead] at hh
      exact .ifThenElse rfl (hIHF hext (BC.Ty.WellFormed.ifThenElse_iff.mp hwσ).2.1 hr'
        (fun R₁ R₂ b p c hR hL => hP (.field 0 :: R₁) R₂ b p c (by simp [hR]) (.ite0 hL)) hh.1)
        hh.2
  | ite1 hr' =>
      simp only [BC.ForgetHead] at hh
      exact .ifThenElse rfl hh.1 (hIHF hext (BC.Ty.WellFormed.ifThenElse_iff.mp hwσ).2.2 hr'
        (fun R₁ R₂ b p c hR hL => hP (.field 1 :: R₁) R₂ b p c (by simp [hR]) (.ite1 hL)) hh.2)

/-- The subtyping half at a path, from the subtyping half at shorter paths and the forgettability
    half at the same path, by recursion on the target's peel size. -/
theorem BC.SubtypeTF.replaceW_aux_m434B {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ₀ : BC.LftCtx} {H : Lifetime → Prop} {a : Option Lifetime} {τp x : BC.Ty}
    (hws : (BC.Ty.mutBorrow a τp x).WellFormed D Δ)
    (hanc : ∀ γ : Option Lifetime, BC.LftLe Γ₀ γ a → (∀ g, γ = some g → ¬ H g) →
      BC.LftDead Γ₀ γ)
    (Pm : BC.PathElems)
    (IH : ∀ Pm' : BC.PathElems, Pm'.length < Pm.length →
      BC.ReplW_m434B D Δ Γ₀ H (.mutBorrow a τp x)
        (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm')
    (hFrep : BC.ReplF_m434B D Δ Γ₀ H (.mutBorrow a τp x)
        (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm) :
    ∀ (k : Nat) {Γ : BC.LftCtx} {Α : BC.LftSet} {σ t σ' : BC.Ty}, BC.Ty.peelSize_m431B t < k →
      BC.KillExt_m434B Γ₀ Γ → σ.WellFormed D Δ → t.WellFormed D Δ → (∀ g ∈ t.lifetimes, ¬ H g) →
      BC.Ty.LoanReplaceFP σ Pm (.mutBorrow a τp x)
        (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) σ' →
      BC.Ty.PromOK_m434B H σ Pm →
      BC.SubtypeTF D Δ Γ Α σ t → BC.SubtypeTF D Δ Γ Α σ' t
  | 0, _, _, _, _, _, hk, _, _, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, Γ, Α, σ, t, σ', hk, hext, hwσ, hwt, hH, hrep, hnmb, h => by
      have hcpx := (BC.Ty.WellFormed.mutBorrow_iff.mp hws).1
      have hwτ : τp.WellFormed D Δ := (BC.Ty.WellFormed.mutBorrow_iff.mp hws).2.1
      have hwW : (BC.Ty.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)).WellFormed D Δ :=
        BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.refl, .bot rfl hwτ, .bot rfl hwτ,
          by simp [BC.LftVar.ClosedIn]⟩
      have hcW := BC.Compat.wImg_m434B (a := a) hcpx
      cases Pm with
      | nil =>
          cases hrep
          exact BC.SubtypeTF.wImage_m434B hD hws hanc (BC.Ty.peelSize_m431B t + 1)
            (Nat.lt_succ_self _) hext hwt hH h
      | cons e Pm' =>
      have hF : ∀ Α' ins, BC.Forgettable D Δ Γ Α' ins σ → BC.Forgettable D Δ Γ Α' ins σ' :=
        fun Α' ins hf => hFrep hext hwσ hrep hnmb hf
      have hcσ : BC.Compat D σ σ' := (BC.Ty.LoanReplaceFP.wf_m348A hrep hwσ hwW hcW).2
      -- the same path, a smaller target
      have IHk : ∀ {Γ₁ : BC.LftCtx} {Α₁ : BC.LftSet} {t₁ : BC.Ty},
          BC.Ty.peelSize_m431B t₁ < k → BC.KillExt_m434B Γ₀ Γ₁ → t₁.WellFormed D Δ →
          (∀ g ∈ t₁.lifetimes, ¬ H g) → BC.SubtypeTF D Δ Γ₁ Α₁ σ t₁ →
          BC.SubtypeTF D Δ Γ₁ Α₁ σ' t₁ := fun hk' hext' hwt' hH' h' =>
        BC.SubtypeTF.replaceW_aux_m434B hD hws hanc (e :: Pm') IH hFrep k hk' hext' hwσ hwt' hH' hrep
          hnmb h'

      have hIH : BC.ReplW_m434B D Δ Γ₀ H (.mutBorrow a τp x)
          (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm' :=
        IH Pm' (by simp)
      have hsub : ∀ {t₁ : BC.Ty}, BC.Ty.LoanAtFP t [e] t₁ → ∀ g ∈ t₁.lifetimes, ¬ H g :=
        fun h₁ g hg => hH g (h₁.lifetimes_subset hg)
      cases h with
      | refl he =>
          subst he
          cases hrep with
          | @box τ τ' _ _ _ hr' =>
              have hL : BC.Ty.LoanAtFP (.box τ) [.deref] τ := .box .nil
              exact .box rfl rfl (hIH hext (hL.wellFormed hwσ) (hL.wellFormed hwσ) (hsub hL) hr'
                (fun R₁ R₂ b p c hR h' => hnmb (.deref :: R₁) R₂ b p c (by simp [hR]) (.box h'))
                (.refl rfl))
          | @tuple τs i τ τ' _ _ _ hget hr' =>
              have hL : BC.Ty.LoanAtFP (.tuple τs) [.field i] τ := .tuple hget .nil
              have hc := hIH hext (hL.wellFormed hwσ) (hL.wellFormed hwσ) (hsub hL) hr'
                (fun R₁ R₂ b p c hR h' => hnmb (.field i :: R₁) R₂ b p c (by simp [hR])
                  (.tuple hget h')) (.refl rfl) (Α := Α) (Γ := Γ)
              refine .tuple rfl rfl (by simp) fun j hj => ?_
              by_cases hji : j = i
              · subst hji
                have e₁ : τs[j]'(by simpa using hj) = τ := (List.getElem?_eq_some_iff.mp hget).2
                simp only [List.getElem_set_self, e₁]
                exact hc
              · simp only [List.getElem_set_ne (Ne.symm hji)]
                exact .refl rfl
          | @cons T n τs υs k υ υ' _ _ _ hget hr' =>
              have hL : BC.Ty.LoanAtFP (.cons T n τs υs) [.field k] υ := .cons hget .nil
              have hc := hIH hext (hL.wellFormed hwσ) (hL.wellFormed hwσ) (hsub hL) hr'
                (fun R₁ R₂ b p c hR h' => hnmb (.field k :: R₁) R₂ b p c (by simp [hR])
                  (.cons hget h')) (.refl rfl) (Α := Α) (Γ := Γ)
              obtain ⟨hwfτs, -, -⟩ := BC.Ty.WellFormed.cons_iff.mp hwσ
              refine .cons rfl rfl rfl (fun j hj => BC.Compat.reflOld rfl) (by simp)
                (fun j hj => ?_) (fun j hj => hwfτs _ (List.getElem_mem hj))
              by_cases hjk : j = k
              · subst hjk
                have e₁ : υs[j]'(by simpa using hj) = υ := (List.getElem?_eq_some_iff.mp hget).2
                simp only [List.getElem_set_self, e₁]
                exact hc
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact .refl rfl
          | @mutBorrow β p c c' _ _ _ hr' =>
              obtain ⟨-, hwp, hwc, hcl⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwσ
              have hβ : BC.LftVar.ofOpt (BC.LftVar.toFree? β) = β :=
                BC.LftVar.ofOpt_toFree?_of_closed hcl
              have hL : BC.Ty.LoanAtFP (.mutBorrow β p c) [.deref] c := .mutBorrow .nil
              refine .mutBorrow (α := BC.LftVar.toFree? β) (β := BC.LftVar.toFree? β) (τ_p := p)
                (τ'_p := p) (τ_c := c') (τ'_c := c) (by simp only [BC.LftVar.monadLift_eq_ofOpt, hβ])
                (by simp only [BC.LftVar.monadLift_eq_ofOpt, hβ]) .refl (.refl rfl) ?_ hwp
              exact hIH hext hwc hwc (hsub hL) hr' (fun R₁ R₂ b' p' c₀ hR h' =>
                hnmb (.deref :: R₁) R₂ b' p' c₀ (by simp [hR]) (.mutBorrow h')) (.refl rfl)
          | @mutLoan α τ τ' _ _ _ hr' =>
              have hL : BC.Ty.LoanAtFP (.mutLoan α τ) [.loan] τ := .mutLoan .nil
              have hcl := (BC.Ty.WellFormed.mutLoan_iff.mp hwσ).2
              have hα : BC.LftVar.ofOpt (BC.LftVar.toFree? α) = α :=
                BC.LftVar.ofOpt_toFree?_of_closed hcl
              refine .mutLoan (α := BC.LftVar.toFree? α) (β := BC.LftVar.toFree? α) (τ := τ') (τ' := τ)
                (by simp only [BC.LftVar.monadLift_eq_ofOpt, hα])
                (by simp only [BC.LftVar.monadLift_eq_ofOpt, hα]) .refl ?_
              exact hIH hext (hL.wellFormed hwσ) (hL.wellFormed hwσ) (hsub hL) hr'
                (fun R₁ R₂ b p c hR h' => hnmb (.loan :: R₁) R₂ b p c (by simp [hR]) (.mutLoan h'))
                (.refl rfl)
          | @shrLoan α τ τ' _ _ _ hr' =>
              have hL : BC.Ty.LoanAtFP (.shrLoan α τ) [.loan] τ := .shrLoan .nil
              have hcl := (BC.Ty.WellFormed.shrLoan_iff.mp hwσ).2
              have hα : BC.LftVar.ofOpt (BC.LftVar.toFree? α) = α :=
                BC.LftVar.ofOpt_toFree?_of_closed hcl
              refine .shrLoan (α := BC.LftVar.toFree? α) (β := BC.LftVar.toFree? α) (τ := τ') (τ' := τ)
                (by simp only [BC.LftVar.monadLift_eq_ofOpt, hα])
                (by simp only [BC.LftVar.monadLift_eq_ofOpt, hα]) .refl ?_
              exact hIH hext (hL.wellFormed hwσ) (hL.wellFormed hwσ) (hsub hL) hr'
                (fun R₁ R₂ b p c hR h' => hnmb (.loan :: R₁) R₂ b p c (by simp [hR]) (.shrLoan h'))
                (.refl rfl)
          | @ite0 sy τ₀ τ₀' τ₁ _ _ _ hr' =>
              have hL : BC.Ty.LoanAtFP (.ifThenElse sy τ₀ τ₁) [.field 0] τ₀ := .ite0 .nil
              exact .ifThenElse rfl rfl (hIH hext (hL.wellFormed hwσ) (hL.wellFormed hwσ) (hsub hL)
                hr' (fun R₁ R₂ b p c hR h' => hnmb (.field 0 :: R₁) R₂ b p c (by simp [hR])
                  (.ite0 h')) (.refl rfl)) (.refl rfl)
          | @ite1 sy τ₀ τ₁ τ₁' _ _ _ hr' =>
              have hL : BC.Ty.LoanAtFP (.ifThenElse sy τ₀ τ₁) [.field 1] τ₁ := .ite1 .nil
              exact .ifThenElse rfl rfl (.refl rfl) (hIH hext (hL.wellFormed hwσ) (hL.wellFormed hwσ)
                (hsub hL) hr' (fun R₁ R₂ b p c hR h' => hnmb (.field 1 :: R₁) R₂ b p c
                  (by simp [hR]) (.ite1 h')) (.refl rfl))
      | bot h0 h1 hf hc hwb =>
          subst h0 h1
          exact .bot rfl rfl (hF _ _ hf) (.trans hc hcσ) hwb
      | mutBorrowDeadRight h1 hd hf hpq hc =>
          exact .mutBorrowDeadRight h1 hd (hF _ _ hf) hpq (.trans (.symm hcσ) hc)
      | shrBorrowDeadRight h1 hd hf hc =>
          exact .shrBorrowDeadRight h1 hd (hF _ _ hf) (.trans (.symm hcσ) hc)
      | @mutLoanRightForget _ _ _ _ α _ τ' h0 h1 hsb hf =>
          subst h0 h1
          have hpe : BC.Ty.PeelR_m431B D Δ Γ Α (.mutLoan α τ') Α τ' := .mutLoan .nil
          exact .mutLoanRightForget rfl rfl (IHk (by simp only [BC.Ty.peelSize_m431B] at hk; omega)
            hext.step (hpe.wellFormed hwt) (fun g hg => hH g (hpe.lifetimes_sub hg)) hsb)
            (hF _ _ hf)
      | @mutLoanRight _ _ _ _ α _ τ' h0 h1 hsb =>
          subst h0 h1
          have hpe : BC.Ty.PeelR_m431B D Δ Γ Α (.mutLoan α τ') Α τ' := .mutLoan .nil
          exact hpe.rebuild (IHk (by simp only [BC.Ty.peelSize_m431B] at hk; omega) hext
            (hpe.wellFormed hwt) (fun g hg => hH g (hpe.lifetimes_sub hg)) hsb)
      | @shrLoanRight _ _ _ _ α _ τ' h0 h1 hsb =>
          subst h0 h1
          have hpe : BC.Ty.PeelR_m431B D Δ Γ Α (.shrLoan α τ') (insert α Α) τ' := .shrLoan .nil
          exact hpe.rebuild (IHk (by simp only [BC.Ty.peelSize_m431B] at hk; omega) hext
            (hpe.wellFormed hwt) (fun g hg => hH g (hpe.lifetimes_sub hg)) hsb)
      | @resLoanRight _ _ _ _ _ β _ _ τ_f h1 hdd hc1 hc2 hsb hw1 hw2 =>
          subst h1
          have hpe := BC.Ty.PeelR_m431B.resLoan (D := D) (Δ := Δ) (Α := Α)
            (u' := .mutLoan β τ_f) hdd hc1 hc2 hw1 hw2 .nil
          exact hpe.rebuild (IHk (by simp only [BC.Ty.peelSize_m431B] at hk ⊢; omega) hext
            (hpe.wellFormed hwt) (fun g hg => hH g (hpe.lifetimes_sub hg)) hsb)
      | @resBorrowRight _ _ _ _ α β τ_p' τ_f h1 hsb hw =>
          subst h1
          have hpe := BC.Ty.PeelR_m431B.resBorrow (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) (α := α)
            (u' := .mutBorrow β τ_f τ_p') hw .nil
          exact hpe.rebuild (IHk (by simp only [BC.Ty.peelSize_m431B] at hk ⊢; omega) hext
            (hpe.wellFormed hwt) (fun g hg => hH g (hpe.lifetimes_sub hg)) hsb)
      | @box _ _ _ _ τa τb h0 h1 hc =>
          subst h0 h1
          cases hrep with
          | box hr' =>
              have hL : BC.Ty.LoanAtFP (.box τa) [.deref] τa := .box .nil
              have hLt : BC.Ty.LoanAtFP (.box τb) [.deref] τb := .box .nil
              exact .box rfl rfl (hIH hext (hL.wellFormed hwσ) (hLt.wellFormed hwt) (hsub hLt) hr'
                (fun R₁ R₂ b p c hR h' => hnmb (.deref :: R₁) R₂ b p c (by simp [hR]) (.box h')) hc)
      | @tuple _ _ _ _ τs₀ τs₁ h0 h1 hlen hall =>
          subst h0 h1
          cases hrep with
          | @tuple _ i τ τ' _ _ _ hget hr' =>
              have hi : i < τs₀.length := (List.getElem?_eq_some_iff.mp hget).1
              have hi' : i < τs₁.length := hlen ▸ hi
              have hL : BC.Ty.LoanAtFP (.tuple τs₀) [.field i] τ := .tuple hget .nil
              have hLt : BC.Ty.LoanAtFP (.tuple τs₁) [.field i] τs₁[i] :=
                .tuple (List.getElem?_eq_getElem hi') .nil
              have e₁ : τs₀[i] = τ := (List.getElem?_eq_some_iff.mp hget).2
              have hci := hall i hi
              rw [e₁] at hci
              have hc := hIH hext (hL.wellFormed hwσ) (hLt.wellFormed hwt) (hsub hLt) hr'
                (fun R₁ R₂ b p c hR h' => hnmb (.field i :: R₁) R₂ b p c (by simp [hR])
                  (.tuple hget h')) hci
              refine .tuple rfl rfl (by simp [hlen]) fun j hj => ?_
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_set_self]
                exact hc
              · simp only [List.getElem_set_ne (Ne.symm hji)]
                exact hall j (by simpa using hj)
      | @cons _ _ _ _ T n τs₀ τs₁ υs₀ υs₁ h0 h1 hlenτ hcomp hlen hall hwf' =>
          subst h0 h1
          cases hrep with
          | @cons _ _ _ _ k υ υ' _ _ _ hget hr' =>
              have hk₀ : k < υs₀.length := (List.getElem?_eq_some_iff.mp hget).1
              have hk₁ : k < υs₁.length := hlen ▸ hk₀
              have hL : BC.Ty.LoanAtFP (.cons T n τs₀ υs₀) [.field k] υ := .cons hget .nil
              have hLt : BC.Ty.LoanAtFP (.cons T n τs₁ υs₁) [.field k] υs₁[k] :=
                .cons (List.getElem?_eq_getElem hk₁) .nil
              have e₁ : υs₀[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
              have hck := hall k hk₀
              rw [e₁] at hck
              have hc := hIH hext (hL.wellFormed hwσ) (hLt.wellFormed hwt) (hsub hLt) hr'
                (fun R₁ R₂ b p c hR h' => hnmb (.field k :: R₁) R₂ b p c (by simp [hR])
                  (.cons hget h')) hck
              refine .cons rfl rfl hlenτ hcomp (by simp [hlen]) (fun j hj => ?_) hwf'
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact hc
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j (by simpa using hj)
      | @consAdt _ _ _ _ T T_d n αs' τs₀ τs₁ υs₀ τf hlen h0 h1 hT hαlen hlenτ hcomp hwf' hn hex
          hfT hlenυ hall =>
          subst h0 h1
          cases hrep with
          | @cons _ _ _ _ k υ υ' _ _ _ hget hr' =>
              subst hfT
              have hk₀ : k < υs₀.length := (List.getElem?_eq_some_iff.mp hget).1
              have hk₁ : k < (T_d.fieldTypes n αs' τs₁).length := hlenυ ▸ hk₀
              have hL : BC.Ty.LoanAtFP (.cons T n τs₀ υs₀) [.field k] υ := .cons hget .nil
              have hdt := BC.SubtypeTF.DescTgt_m186B.consAdt (D := D) (Δ := Δ) hT hlen hk₁
              have e₁ : υs₀[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
              have hck := hall k hk₀
              rw [e₁] at hck
              have hc := hIH hext (hL.wellFormed hwσ) (hdt.1 hD hwt)
                (fun g hg => hH g (Env.fieldTypes_lifetimes_subset_arl (List.getElem_mem hk₁) hg))
                hr' (fun R₁ R₂ b p c hR h' => hnmb (.field k :: R₁) R₂ b p c (by simp [hR])
                  (.cons hget h')) hck
              refine .consAdt hlen rfl rfl hT hαlen hlenτ hcomp hwf' hn hex rfl (by simp [hlenυ])
                fun j hj => ?_
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact hc
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j (by simpa using hj)
      | @mutLoan _ _ _ _ α β τa τb h0 h1 hle hc =>
          subst h0 h1
          cases hrep with
          | mutLoan hr' =>
              have hL : BC.Ty.LoanAtFP (.mutLoan α τa) [.loan] τa := .mutLoan .nil
              have hLt : BC.Ty.LoanAtFP (.mutLoan β τb) [.loan] τb := .mutLoan .nil
              exact .mutLoan rfl rfl hle (hIH hext (hL.wellFormed hwσ) (hLt.wellFormed hwt)
                (hsub hLt) hr' (fun R₁ R₂ b p c hR h' => hnmb (.loan :: R₁) R₂ b p c
                  (by simp [hR]) (.mutLoan h')) hc)
      | @shrLoan _ _ _ _ α β τa τb h0 h1 hle hc =>
          subst h0 h1
          cases hrep with
          | shrLoan hr' =>
              have hL : BC.Ty.LoanAtFP (.shrLoan α τa) [.loan] τa := .shrLoan .nil
              have hLt : BC.Ty.LoanAtFP (.shrLoan β τb) [.loan] τb := .shrLoan .nil
              exact .shrLoan rfl rfl hle (hIH hext (hL.wellFormed hwσ) (hLt.wellFormed hwt)
                (hsub hLt) hr' (fun R₁ R₂ b p c hR h' => hnmb (.loan :: R₁) R₂ b p c
                  (by simp [hR]) (.shrLoan h')) hc)
      | @shrLoanSubsumed _ _ _ _ α β τa τb h0 h1 hb hle hc =>
          subst h0 h1
          cases hrep with
          | shrLoan hr' =>
              have hL : BC.Ty.LoanAtFP (.shrLoan α τa) [.loan] τa := .shrLoan .nil
              exact .shrLoanSubsumed rfl rfl hb hle (hIH hext (hL.wellFormed hwσ) hwt hH hr'
                (fun R₁ R₂ b p c hR h' => hnmb (.loan :: R₁) R₂ b p c (by simp [hR])
                  (.shrLoan h')) hc)
      | @shrLoanDeadLeft _ _ _ _ α τa τb h0 h1 hd hc =>
          subst h0 h1
          cases hrep with
          | shrLoan hr' =>
              have hL : BC.Ty.LoanAtFP (.shrLoan α τa) [.loan] τa := .shrLoan .nil
              exact .shrLoanDeadLeft rfl rfl hd (hIH hext (hL.wellFormed hwσ) hwt hH hr'
                (fun R₁ R₂ b p c hR h' => hnmb (.loan :: R₁) R₂ b p c (by simp [hR])
                  (.shrLoan h')) hc)
      | @mutLoanDeadLeft _ _ _ _ α τa τb h0 h1 hd hc =>
          subst h0 h1
          cases hrep with
          | mutLoan hr' =>
              have hL : BC.Ty.LoanAtFP (.mutLoan α τa) [.loan] τa := .mutLoan .nil
              exact .mutLoanDeadLeft rfl rfl hd (hIH hext (hL.wellFormed hwσ) hwt hH hr'
                (fun R₁ R₂ b p c hR h' => hnmb (.loan :: R₁) R₂ b p c (by simp [hR])
                  (.mutLoan h')) hc)
      | @ifThenElse _ _ _ _ τa₀ τa₁ τb₀ τb₁ sy h0 h1 hc0 hc1 =>
          subst h0 h1
          cases hrep with
          | ite0 hr' =>
              have hL : BC.Ty.LoanAtFP (.ifThenElse sy τa₀ τa₁) [.field 0] τa₀ := .ite0 .nil
              have hLt : BC.Ty.LoanAtFP (.ifThenElse sy τb₀ τb₁) [.field 0] τb₀ := .ite0 .nil
              exact .ifThenElse rfl rfl (hIH hext (hL.wellFormed hwσ) (hLt.wellFormed hwt)
                (hsub hLt) hr' (fun R₁ R₂ b p c hR h' => hnmb (.field 0 :: R₁) R₂ b p c
                  (by simp [hR]) (.ite0 h')) hc0) hc1
          | ite1 hr' =>
              have hL : BC.Ty.LoanAtFP (.ifThenElse sy τa₀ τa₁) [.field 1] τa₁ := .ite1 .nil
              have hLt : BC.Ty.LoanAtFP (.ifThenElse sy τb₀ τb₁) [.field 1] τb₁ := .ite1 .nil
              exact .ifThenElse rfl rfl hc0 (hIH hext (hL.wellFormed hwσ) (hLt.wellFormed hwt)
                (hsub hLt) hr' (fun R₁ R₂ b p c hR h' => hnmb (.field 1 :: R₁) R₂ b p c
                  (by simp [hR]) (.ite1 h')) hc1)
      | @mutBorrow _ _ _ _ α β τa τb ca cb h0 h1 hge hp hc hwfp =>
          subst h0 h1
          cases hrep with
          | mutBorrow hr' =>
              have hL : BC.Ty.LoanAtFP (.mutBorrow α τa ca) [.deref] ca := .mutBorrow .nil
              have hLt : BC.Ty.LoanAtFP (.mutBorrow β τb cb) [.deref] cb := .mutBorrow .nil
              exact .mutBorrow rfl rfl hge hp (hIH hext (hL.wellFormed hwσ) (hLt.wellFormed hwt)
                (hsub hLt) hr' (fun R₁ R₂ b' p' c₀ hR h' => hnmb (.deref :: R₁) R₂ b' p' c₀
                  (by simp [hR]) (.mutBorrow h')) hc) hwfp
      | _ =>
          subst_vars
          cases hrep

/-- **Replacing a mutable borrow with an anchored view by `W` keeps every typing and every
    forgettability** (round m434B): for `C = &a mut (τ_p | x)` whose view `a` is ANCHORED, read in a
    source along an `SLPathFP`-like path (it may cross mutable borrows, whose promises name no
    `H`-lifetime), every trans-free typing of the source (in any kill extension of `Γ₀`, target
    well formed and naming no `H`-lifetime) types the replaced source, and every forgettability of
    the source holds of the replaced one: at `C` itself `W` types every image
    (`BC.SubtypeTF.wImage_m434B`) and is forgettable; forget leaves and RightForget use the
    forgettability half; congruences (crossed mutable borrows included), loan-Right layers,
    source-side loan rules and Subtype-Cons-Adt recurse. Mutual recursion on the path length. -/
theorem BC.SubtypeTF.replaceWF_m434B {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ₀ : BC.LftCtx} {H : Lifetime → Prop} {a : Option Lifetime} {τp x : BC.Ty}
    (hws : (BC.Ty.mutBorrow a τp x).WellFormed D Δ)
    (hanc : ∀ γ : Option Lifetime, BC.LftLe Γ₀ γ a → (∀ g, γ = some g → ¬ H g) →
      BC.LftDead Γ₀ γ) :
    ∀ (n : Nat) (Pm : BC.PathElems), Pm.length < n →
      BC.ReplW_m434B D Δ Γ₀ H (.mutBorrow a τp x)
          (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm ∧
        BC.ReplF_m434B D Δ Γ₀ H (.mutBorrow a τp x)
          (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm
  | 0, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, Pm, hn => by
      have IH : ∀ Pm' : BC.PathElems, Pm'.length < Pm.length →
          BC.ReplW_m434B D Δ Γ₀ H (.mutBorrow a τp x)
              (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm' ∧
            BC.ReplF_m434B D Δ Γ₀ H (.mutBorrow a τp x)
              (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm' :=
        fun Pm' hlt => BC.SubtypeTF.replaceWF_m434B hD hws hanc n Pm' (by omega)
      have hF : BC.ReplF_m434B D Δ Γ₀ H (.mutBorrow a τp x)
          (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) Pm :=
        BC.Forgettable.replaceF_aux_m434B hD Pm (fun Pm' hlt => (IH Pm' hlt).1)
          (fun Pm' hlt => (IH Pm' hlt).2)
      refine ⟨fun hext hwσ hwt hH hrep hP h => ?_, hF⟩
      exact BC.SubtypeTF.replaceW_aux_m434B hD hws hanc Pm (fun Pm' hlt => (IH Pm' hlt).1) hF _
        (Nat.lt_succ_self _) hext hwσ hwt hH hrep hP h

/-- Proof-only (round m434B): **a forget-shaped typing `s ≤ t`**: a forget leaf (Subtype-Bot,
    Subtype-MutableBorrow- / -SharedBorrow-Dead-Right) under loan-Right layers of the target
    (MutableLoan-Right, MutableLoan-RightForget — the leaf then in the killed context —,
    SharedLoan-Right, ReservedLoan-Right at a dead reservation, ReservedBorrow-Right). Such a typing
    reads `s` only through its forgettability and its compatibility (`.replace`). -/
inductive BC.SubtypeTF.ForgetShape_m434B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) :
    BC.LftCtx → BC.LftSet → BC.Ty → BC.Ty → Prop
  | bot {Γ : BC.LftCtx} {Α : BC.LftSet} {s A : BC.Ty} :
      BC.Forgettable D Δ Γ Α false s → BC.Compat D A s → A.WellFormed D Δ →
      BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s (.bot A)
  | mutDR {Γ : BC.LftCtx} {Α : BC.LftSet} {s : BC.Ty} {β : Option Lifetime} {p q : BC.Ty} :
      BC.LftDead Γ β → BC.Forgettable D Δ Γ Α false s → BC.Compat D p q →
      BC.Compat D s (.mutBorrow β p q) →
      BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s (.mutBorrow β p q)
  | shrDR {Γ : BC.LftCtx} {Α : BC.LftSet} {s : BC.Ty} {β : Option Lifetime} {τ : BC.Ty} :
      BC.LftDead Γ β → BC.Forgettable D Δ Γ Α false s → BC.Compat D s (.shrBorrow β τ) →
      BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s (.shrBorrow β τ)
  | mutLoanR {Γ : BC.LftCtx} {Α : BC.LftSet} {s : BC.Ty} {α : Option Lifetime} {τ' : BC.Ty} :
      BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s τ' →
      BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s (.mutLoan α τ')
  | mutLoanRF {Γ : BC.LftCtx} {Α : BC.LftSet} {s : BC.Ty} {α : Option Lifetime} {τ' : BC.Ty} :
      BC.SubtypeTF.ForgetShape_m434B D Δ (Γ.killOpt α) Α s τ' → BC.Forgettable D Δ Γ Α true s →
      BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s (.mutLoan α τ')
  | shrLoanR {Γ : BC.LftCtx} {Α : BC.LftSet} {s : BC.Ty} {α : Option Lifetime} {τ' : BC.Ty} :
      BC.SubtypeTF.ForgetShape_m434B D Δ Γ (insert α Α) s τ' →
      BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s (.shrLoan α τ')
  | resLoanR {Γ : BC.LftCtx} {Α : BC.LftSet} {s : BC.Ty} {α β : Option Lifetime}
      {τ_p τ_c τ_f : BC.Ty} :
      BC.LftDead Γ α → BC.Compat D τ_p τ_c → BC.Compat D τ_c τ_f → τ_p.WellFormed D Δ →
      τ_c.WellFormed D Δ → BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s (.mutLoan β τ_f) →
      BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s (.resLoan α τ_p τ_c β τ_f)
  | resBorrowR {Γ : BC.LftCtx} {Α : BC.LftSet} {s : BC.Ty} {α β : Option Lifetime}
      {τ_p τ_f : BC.Ty} :
      τ_f.WellFormed D Δ → BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s (.mutBorrow β τ_f τ_p) →
      BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s (.resBorrow α τ_p β τ_f)

namespace BC.SubtypeTF.ForgetShape_m434B

variable {Δ : BC.TyVarCtx}

theorem replace {Γ : BC.LftCtx} {Α : BC.LftSet} {s t : BC.Ty}
    (h : BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s t) :
    ∀ N : BC.Ty, (∀ Γ' Α' ins, BC.Forgettable D Δ Γ' Α' ins s → BC.Forgettable D Δ Γ' Α' ins N) →
      BC.Compat D s N → BC.SubtypeTF D Δ Γ Α N t := by
  induction h with
  | bot hf hc hw => exact fun N hF hcN => .bot rfl rfl (hF _ _ _ hf) (.trans hc hcN) hw
  | mutDR hd hf hpq hct =>
      exact fun N hF hcN => .mutBorrowDeadRight rfl hd (hF _ _ _ hf) hpq (.trans (.symm hcN) hct)
  | shrDR hd hf hct =>
      exact fun N hF hcN => .shrBorrowDeadRight rfl hd (hF _ _ _ hf) (.trans (.symm hcN) hct)
  | mutLoanR _ ih => exact fun N hF hcN => .mutLoanRight rfl rfl (ih N hF hcN)
  | mutLoanRF _ hf ih =>
      exact fun N hF hcN => .mutLoanRightForget rfl rfl (ih N hF hcN) (hF _ _ _ hf)
  | shrLoanR _ ih => exact fun N hF hcN => .shrLoanRight rfl rfl (ih N hF hcN)
  | resLoanR hd hc1 hc2 hw1 hw2 _ ih =>
      exact fun N hF hcN => .resLoanRight rfl hd hc1 hc2 (ih N hF hcN) hw1 hw2
  | resBorrowR hw _ ih => exact fun N hF hcN => .resBorrowRight rfl (ih N hF hcN) hw

theorem forg {Γ : BC.LftCtx} {Α : BC.LftSet} {s t : BC.Ty}
    (h : BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α s t) :
    ∃ (Α' : BC.LftSet) (ins : Bool), BC.Forgettable D Δ Γ Α' ins s := by
  induction h with
  | bot hf => exact ⟨_, _, hf⟩
  | mutDR _ hf => exact ⟨_, _, hf⟩
  | shrDR _ hf => exact ⟨_, _, hf⟩
  | mutLoanR _ ih => exact ih
  | mutLoanRF _ hf => exact ⟨_, _, hf⟩
  | shrLoanR _ ih => exact ih
  | resLoanR _ _ _ _ _ _ ih => exact ih
  | resBorrowR _ _ ih => exact ih

end BC.SubtypeTF.ForgetShape_m434B

/-- **An AWc step wrapping a mutable borrow of an activated content by `W`** (round m434B;
    `Env.ExitWrapDRStepActC_m419I.of_nodeCur` at the dead image `W = &∅ mut (⊥τ_p | ⊥τ_p)`): from
    the borrow's forgettability at any index (index-free, `BC.Forgettable.mutBorrow_anyIndex_m361I`),
    the re-check of the written content against the stored typing, and the content-level crossing
    fact of the write. -/
theorem Env.ExitWrapDRStepActC_m419I.of_wrapW_m434B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c))
    (hP : c.LoanSpineAlong false R) (hrM : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hfM : ∃ (Α'' : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins (.mutBorrow α τ_p w.toBC))
    (hre : ∀ c', Write c R
        (.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutBorrow β τ_f τ_p₁))
    (hxf : ∀ c', Write c R
        (.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' R) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨-, hwfc, -⟩ := hwfK₀
  have hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfc
  have hMwf := Value.WellFormed.read_at_spine hrM hcwf (Value.LoanSpineAlong.foldedSpine R hP)
  have hwM : (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
    have h := (hMwf.weak hD).toBCWF
    simpa only [Value.toBC] using h
  have hwτ : τ_p.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutBorrow_iff.mp hwM).2.1
  have hcomp : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC
      (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) := by
    simpa only [Value.toBC] using
      BC.Compat.wImg_m434B (a := α) (BC.Ty.WellFormed.mutBorrow_iff.mp hwM).1
  have hwTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.refl, .bot rfl hwτ, .bot rfl hwτ,
      by simp [BC.LftVar.ClosedIn]⟩
  have hvTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).ValidLifetimes (Env.hctx Γ Ω) := by
    simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes, BC.LftValid, BC.LftVar.toFree?]
  obtain ⟨Α'', ins, hf⟩ := hfM
  have hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC := by
    simpa only [Value.toBC] using BC.Forgettable.mutBorrow_anyIndex_m361I hD hwM hf ∅ false
  exact Env.ExitWrapDRStepActC_m419I.of_nodeCur hwf hhw hget hcur hQ hrK ⟨_, _, _, _, _, rfl⟩ rfl rfl hwfK hcwf hP
    hrM hfB (.emptyDead rfl) hcomp hwTb hvTb (fun c' hw => (hre c' hw).toSubtype)
    fun c' out hw hwo => Env.CrossFactW_m419I.of_arbX_m431B hget hrK (hxf c' hw) hwo

/-- **The content-level crossing fact passes a segment crossing no mutable borrow** (round m434B):
    a fact for a write at `P₁` gives the fact for a write at `P₁ ++ Rm` when no node read strictly
    above the end of `Rm` from the node at `P₁` is a mutable borrow. -/
theorem Env.ArbContentXF_m431B.extend_m434B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {p : Nat}
    {P₀ : PathElems} {c c' v₁ : Value} {P₁ Rm : PathElems}
    (h : Env.ArbContentXF_m431B D Δ Γ Ω p P₀ c c' P₁) (hr₁ : Read c P₁ v₁)
    (hnm : ∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y →
      ∀ (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value),
        y ≠ .mutBorrow ℓ β₀ β' σ_0 σ u₀) :
    Env.ArbContentXF_m431B D Δ Γ Ω p P₀ c c' (P₁ ++ Rm) := by
  intro R' S ℓ β₀ β' σ_0 σ u₀ u₀' hR hS hr hr' hh hp hch
  rcases List.append_eq_append_iff.mp hR with ⟨a', hR', hRm⟩ | ⟨c'', hP₁, hS'⟩
  · subst hR'
    obtain ⟨m, hm, hmr⟩ := hr.split
    cases Read.det hm hr₁
    exact absurd rfl (hnm a' S _ hRm hS hmr ℓ β₀ β' σ_0 σ u₀)
  · cases c'' with
    | nil =>
        simp only [List.append_nil] at hP₁
        subst hP₁
        cases Read.det hr hr₁
        simp only [List.nil_append] at hS'
        exact absurd rfl (hnm [] S _ (by simp [hS']) hS (.base rfl rfl) ℓ β₀ β' σ_0 σ u₀)
    | cons e c₁ =>
        exact h R' (e :: c₁) ℓ β₀ β' σ_0 σ u₀ u₀' hP₁ (List.cons_ne_nil _ _) hr hr' hh hp hch

/-- **The content-level crossing fact passes a segment whose crossed mutable borrows are not
    hidden-unprotected** (round m434B; `extend_m434B` with crossed borrows allowed). -/
theorem Env.ArbContentXF_m431B.extendNA_m434B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {p : Nat}
    {P₀ : PathElems} {c c' v₁ : Value} {P₁ Rm : PathElems}
    (h : Env.ArbContentXF_m431B D Δ Γ Ω p P₀ c c' P₁) (hr₁ : Read c P₁ v₁)
    (hnm : ∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y →
      ∀ (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value),
        y = .mutBorrow ℓ β₀ β' σ_0 σ u₀ → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω → False) :
    Env.ArbContentXF_m431B D Δ Γ Ω p P₀ c c' (P₁ ++ Rm) := by
  intro R' S ℓ β₀ β' σ_0 σ u₀ u₀' hR hS hr hr' hh hp hch
  rcases List.append_eq_append_iff.mp hR with ⟨a', hR', hRm⟩ | ⟨c'', hP₁, hS'⟩
  · subst hR'
    obtain ⟨m, hm, hmr⟩ := hr.split
    cases Read.det hm hr₁
    exact (hnm a' S _ hRm hS hmr ℓ β₀ β' σ_0 σ u₀ rfl hh hp).elim
  · cases c'' with
    | nil =>
        simp only [List.append_nil] at hP₁
        subst hP₁
        cases Read.det hr hr₁
        simp only [List.nil_append] at hS'
        exact (hnm [] S _ (by simp [hS']) hS (.base rfl rfl) ℓ β₀ β' σ_0 σ u₀ rfl hh hp).elim
    | cons e c₁ =>
        exact h R' (e :: c₁) ℓ β₀ β' σ_0 σ u₀ u₀' hP₁ (List.cons_ne_nil _ _) hr hr' hh hp hch

/-- Proof-only (round m434B): the value is a mutable borrow. -/
def Value.IsMB_m434B (v : Value) : Prop :=
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    v = .mutBorrow ℓ α₀ α τ_p_0 τ_p w

/-- Proof-only (round m434B): the value is a reserved loan with a current (`RL(true)`). -/
def Value.IsRLt_m434B (v : Value) : Prop :=
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (w : Value) (vis : Bool)
    (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
    v = .resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs

theorem Value.SLPathFP.ite_m434B {s : SymbolicId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Ty}
    {R : PathElems} {P : BC.PathElems} (h : v.SLPathFP R P) :
    ∃ P', (Value.ifThenElse s b v τ_i_0 τ).SLPathFP (.ifThenElse :: R) P' := by
  cases b with
  | true => exact ⟨_, .iteT h⟩
  | false => exact ⟨_, .iteF h⟩

theorem Value.SLPathFP.shr_m434B {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    {R : PathElems} {P : BC.PathElems} (h : v.SLPathFP R P) :
    ∃ P', (Value.shrLoan vis ℓ α v).SLPathFP (.loan :: R) P' := by
  cases vis with
  | true => exact ⟨_, .shrLoanVis h⟩
  | false => exact ⟨_, .shrLoanHid h⟩

theorem Value.SLPathFP.consVis_m434B {N c : Value} {e : PathElem}
    (hc : N.visibleChildAt e = some c) (hmb : ¬ N.IsMB_m434B) (hrl : ¬ N.IsRLt_m434B)
    {R : PathElems} {P : BC.PathElems} (h : c.SLPathFP R P) :
    ∃ P', N.SLPathFP (e :: R) P' := by
  unfold Value.visibleChildAt at hc
  split at hc
  next => exact ⟨_, .tuple hc h⟩
  next => exact absurd ⟨_, _, _, _, _, _, rfl⟩ hmb
  next =>
    cases hc
    exact ⟨_, .fakeMutLoan h⟩
  next =>
    cases hc
    exact Value.SLPathFP.shr_m434B h
  next => exact absurd ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ hrl
  next =>
    cases hc
    exact ⟨_, .box h⟩
  next => exact ⟨_, .adt hc h⟩
  next =>
    cases hc
    exact Value.SLPathFP.ite_m434B h
  next => cases hc

/-- **The first mutable borrow or reserved loan with a current below a node** (round m434B): along
    a visible path of `N` ending at a mutable borrow, the first node `C` that is a mutable borrow or
    an `RL(true)` (no such node strictly above it); when `C` is a mutable borrow the segment is an
    `SLPathFP` path. -/
theorem Value.VisibleAlong.firstMB_m434B :
    ∀ (R : PathElems) {N M : Value}, N.VisibleAlong R → Read N R M → M.IsMB_m434B →
      ∃ (Rm R₃ : PathElems) (C : Value), R = Rm ++ R₃ ∧ Read N Rm C ∧
        (∀ X S y, Rm = X ++ S → S ≠ [] → Read N X y → ¬ y.IsMB_m434B ∧ ¬ y.IsRLt_m434B) ∧
        ((∃ Pm, N.SLPathFP Rm Pm) ∧ C.IsMB_m434B ∨ C.IsRLt_m434B)
  | [], N, M, _, hr, hM => by
      cases Read.det hr (.base rfl rfl)
      refine ⟨[], [], N, rfl, .base rfl rfl, fun X S y hX hS _ => ?_, .inl ⟨⟨[], .nil⟩, hM⟩⟩
      obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp hX.symm
      exact absurd rfl hS
  | e :: R, N, M, hv, hr, hM => by
      have hnil : ∀ X S (y : Value), ([] : PathElems) = X ++ S → S ≠ [] → Read N X y →
          ¬ y.IsMB_m434B ∧ ¬ y.IsRLt_m434B := by
        intro X S y hX hS _
        obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp hX.symm
        exact absurd rfl hS
      by_cases hmb : N.IsMB_m434B
      · exact ⟨[], e :: R, N, rfl, .base rfl rfl, hnil, .inl ⟨⟨[], .nil⟩, hmb⟩⟩
      by_cases hrl : N.IsRLt_m434B
      · exact ⟨[], e :: R, N, rfl, .base rfl rfl, hnil, .inr hrl⟩
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      have hch := Value.childAt_of_visibleChildAt hc
      obtain ⟨c', hc', hrc⟩ := Read.cons_iff.mp hr
      rw [hch] at hc'
      cases hc'
      obtain ⟨Rm, R₃, C, rfl, hrC, hpre, hout⟩ := Value.VisibleAlong.firstMB_m434B R hcv hrc hM
      refine ⟨e :: Rm, R₃, C, rfl, Read.cons_iff.mpr ⟨c, hch, hrC⟩, ?_, ?_⟩
      · intro X S y hX hS hy
        cases X with
        | nil =>
            cases Read.det hy (.base rfl rfl)
            exact ⟨hmb, hrl⟩
        | cons e' X' =>
            simp only [List.cons_append, List.cons.injEq] at hX
            obtain ⟨rfl, hX⟩ := hX
            obtain ⟨c₁, hc₁, hy'⟩ := Read.cons_iff.mp hy
            rw [hch] at hc₁
            cases hc₁
            exact hpre X' S y hX hS hy'
      · rcases hout with ⟨⟨Pm, hPm⟩, hC⟩ | hC
        · exact .inl ⟨Value.SLPathFP.consVis_m434B hc hmb hrl hPm, hC⟩
        · exact .inr hC

/-- A visible step at a node that is not a reserved loan with a current extends an `SLPathFP` path. -/
theorem Value.SLPathFP.consVisR_m434B {N c : Value} {e : PathElem}
    (hc : N.visibleChildAt e = some c) (hrl : ¬ N.IsRLt_m434B)
    {R : PathElems} {P : BC.PathElems} (h : c.SLPathFP R P) :
    ∃ P', N.SLPathFP (e :: R) P' := by
  unfold Value.visibleChildAt at hc
  split at hc
  next => exact ⟨_, .tuple hc h⟩
  next =>
    cases hc
    exact ⟨_, .mutBorrow h⟩
  next =>
    cases hc
    exact ⟨_, .fakeMutLoan h⟩
  next =>
    cases hc
    exact Value.SLPathFP.shr_m434B h
  next => exact absurd ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ hrl
  next =>
    cases hc
    exact ⟨_, .box h⟩
  next => exact ⟨_, .adt hc h⟩
  next =>
    cases hc
    exact Value.SLPathFP.ite_m434B h
  next => cases hc

/-- **The first node satisfying `Pr` or a reserved loan with a current below a node** (round
    m434B): along a visible path of `N` ending at a node satisfying `Pr`, the first node `C` that
    satisfies `Pr` or is an `RL(true)`; when `C` satisfies `Pr` the segment is an `SLPathFP`
    path. -/
theorem Value.VisibleAlong.firstP_m434B (Pr : Value → Prop) :
    ∀ (R : PathElems) {N M : Value}, N.VisibleAlong R → Read N R M → Pr M →
      ∃ (Rm R₃ : PathElems) (C : Value), R = Rm ++ R₃ ∧ Read N Rm C ∧
        (∀ X S y, Rm = X ++ S → S ≠ [] → Read N X y → ¬ Pr y ∧ ¬ y.IsRLt_m434B) ∧
        ((∃ Pm, N.SLPathFP Rm Pm) ∧ Pr C ∨ C.IsRLt_m434B)
  | [], N, M, _, hr, hM => by
      cases Read.det hr (.base rfl rfl)
      refine ⟨[], [], N, rfl, .base rfl rfl, fun X S y hX hS _ => ?_, .inl ⟨⟨[], .nil⟩, hM⟩⟩
      obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp hX.symm
      exact absurd rfl hS
  | e :: R, N, M, hv, hr, hM => by
      have hnil : ∀ X S (y : Value), ([] : PathElems) = X ++ S → S ≠ [] → Read N X y →
          ¬ Pr y ∧ ¬ y.IsRLt_m434B := by
        intro X S y hX hS _
        obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp hX.symm
        exact absurd rfl hS
      by_cases hmb : Pr N
      · exact ⟨[], e :: R, N, rfl, .base rfl rfl, hnil, .inl ⟨⟨[], .nil⟩, hmb⟩⟩
      by_cases hrl : N.IsRLt_m434B
      · exact ⟨[], e :: R, N, rfl, .base rfl rfl, hnil, .inr hrl⟩
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      have hch := Value.childAt_of_visibleChildAt hc
      obtain ⟨c', hc', hrc⟩ := Read.cons_iff.mp hr
      rw [hch] at hc'
      cases hc'
      obtain ⟨Rm, R₃, C, rfl, hrC, hpre, hout⟩ := Value.VisibleAlong.firstP_m434B Pr R hcv hrc hM
      refine ⟨e :: Rm, R₃, C, rfl, Read.cons_iff.mpr ⟨c, hch, hrC⟩, ?_, ?_⟩
      · intro X S y hX hS hy
        cases X with
        | nil =>
            cases Read.det hy (.base rfl rfl)
            exact ⟨hmb, hrl⟩
        | cons e' X' =>
            simp only [List.cons_append, List.cons.injEq] at hX
            obtain ⟨rfl, hX⟩ := hX
            obtain ⟨c₁, hc₁, hy'⟩ := Read.cons_iff.mp hy
            rw [hch] at hc₁
            cases hc₁
            exact hpre X' S y hX hS hy'
      · rcases hout with ⟨⟨Pm, hPm⟩, hC⟩ | hC
        · exact .inl ⟨Value.SLPathFP.consVisR_m434B hc hrl hPm, hC⟩
        · exact .inr hC

/-- **The BC segment to the first mutable borrow crosses no mutable borrow** (round m434B;
    `Value.SLPathFP.firstMB_m362B` at a node that is already the first). -/
theorem Value.SLPathFP.firstMBExact_m434B {N : Value} {Rm : PathElems} {Pm : BC.PathElems}
    (hsm : N.SLPathFP Rm Pm) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hrC : Read N Rm (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hpre : ∀ X S y, Rm = X ++ S → S ≠ [] → Read N X y → ¬ y.IsMB_m434B) :
    ∃ Pm' : BC.PathElems, N.SLPathFP Rm Pm' ∧
      ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
        Pm' = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c) := by
  obtain ⟨Rm₀, R₃, Pm₀, ℓc, αc₀, αc, τc_0, τc, wc, hR, hsm₀, hrC₀, hnmb⟩ := hsm.firstMB_m362B hrC
  cases R₃ with
  | nil =>
      simp only [List.append_nil] at hR
      subst hR
      exact ⟨Pm₀, hsm₀, hnmb⟩
  | cons e R₃' =>
      exact absurd ⟨_, _, _, _, _, _, rfl⟩ (hpre Rm₀ (e :: R₃') _ hR (List.cons_ne_nil _ _) hrC₀)

/-- **WRAP-MB in an activated content, abstract re-check** (round m434B; m362B's
    `Env.wrapViaMB_coreJ_m410I` for an ARB's content): the lockstep of the stored typing reaches a
    forgettable node `v₁` (image `τ₁`); the first mutable borrow `C` below `v₁` on the subject's
    path (an `SLPathFP` segment crossing no mutable borrow) is wrapped by `W`, and `hJ` re-checks
    the written `v₁` against `τ₁`. `C` is forgettable (descended from `v₁`'s forgettability,
    index-free); the crossing facts above `v₁` come from DEAD-GOOD (`hxf`), the segment below crosses
    no mutable borrow (`Env.ArbContentXF_m431B.extend_m434B`). -/
theorem Env.ExitWrapDRStepActC_m419I.of_wrapSeg_m434B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {P₁ Rm : PathElems} {Α' : BC.LftSet}
    {τ₁ : BC.Ty} {v₁ : Value} {Pm : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c))
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c
      (.mutBorrow β τ_f τ_p₁) P₁ Α' τ₁)
    (hr₁ : Read c P₁ v₁) (hP : c.LoanSpineAlong false (P₁ ++ Rm))
    (hsm : v₁.SLPathFP Rm Pm) (hrC : Read v₁ Rm (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hpre : ∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y → ¬ y.IsMB_m434B)
    (hwv : v₁.toBC.WellFormed D Δ.toBC)
    (hfv : ∃ (Α'' : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins v₁.toBC)
    (hJ : ∀ (Pm' : BC.PathElems) (y' : BC.Ty), v₁.SLPathFP Rm Pm' →
      (∀ (R₁ R₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
        Pm' = R₁ ++ .deref :: R₂ → ¬ BC.Ty.LoanAtFP v₁.toBC R₁ (.mutBorrow b p c)) →
      BC.Ty.LoanReplaceFP v₁.toBC Pm' (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC
        (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) y' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' y' τ₁)
    (hxf : ∀ nd c', Write c P₁ nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC τ₁ →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' P₁) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨Pm', hsm', hnmb⟩ := hsm.firstMBExact_m434B hrC hpre
  set C : Value := .mutBorrow ℓ α₀ α τ_p_0 τ_p w with hCdef
  have hLC := hsm'.read_toBC hrC
  have hwC : C.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwv
  have hwM : (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
    simpa only [C, Value.toBC] using hwC
  have hwτ : τ_p.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutBorrow_iff.mp hwM).2.1
  have hcomp : BC.Compat D C.toBC (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) := by
    simpa only [C, Value.toBC] using
      BC.Compat.wImg_m434B (a := α) (BC.Ty.WellFormed.mutBorrow_iff.mp hwM).1
  have hwTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.refl, .bot rfl hwτ, .bot rfl hwτ,
      by simp [BC.LftVar.ClosedIn]⟩
  obtain ⟨Α0, ins0, hf0⟩ := hfv
  obtain ⟨Α'', ins'', hfC⟩ := hLC.forgettable_m362B hD hwv hf0
  have hpreM : ∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y →
      ∀ (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value),
        y ≠ .mutBorrow ℓ β₀ β' σ_0 σ u₀ := by
    intro X S y hX hS hy ℓ' β₀ β' σ_0 σ u₀ he
    exact hpre X S y hX hS hy ⟨_, _, _, _, _, _, he⟩
  have key : ∀ c', Write c (P₁ ++ Rm)
      (.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p) (some C)) c' →
      ∃ y', Write c P₁ y' c' ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' y'.toBC τ₁ := by
    intro c' hw
    obtain ⟨y, y', hry, hwy, hwv'⟩ := Write.split hw
    cases Read.det hry hr₁
    have hrep := hsm'.write_toBC hrC hwy
    have hbto : (Value.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
        (some C)).toBC = .mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p) := by
      simp only [Value.toBC]
    rw [hbto] at hrep
    exact ⟨y', hwv', hJ Pm' y'.toBC hsm' hnmb hrep⟩
  refine Env.ExitWrapDRStepActC_m419I.of_wrapW_m434B hwf hhw hget hcur hQ hrK hP
    (hr₁.append hrC) ⟨Α'', ins'', by simpa only [C, Value.toBC] using hfC⟩ (fun c' hw => ?_)
    (fun c' hw => ?_)
  · obtain ⟨y', hwy, hs⟩ := key c' hw
    exact hcong.rebuild hwy hs
  · obtain ⟨y', hwy, hs⟩ := key c' hw
    exact (hxf y' c' hwy hs).extend_m434B hr₁ hpreM

/-- **WRAP at a mutable borrow below a forgettable stop, through borrows that are not
    hidden-unprotected** (round m434B; `of_wrapSeg_m434B` with crossed borrows allowed): the node `C`
    at the end of the `SLPathFP` segment `Rm` below the stop `v₁` is wrapped by `W`, `hJ` re-checks
    the written `v₁` against its image. -/
theorem Env.ExitWrapDRStepActC_m419I.of_wrapSegA_m434B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {P₁ Rm : PathElems} {Α' : BC.LftSet}
    {τ₁ : BC.Ty} {v₁ : Value} {Pm : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c))
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c
      (.mutBorrow β τ_f τ_p₁) P₁ Α' τ₁)
    (hr₁ : Read c P₁ v₁) (hP : c.LoanSpineAlong false (P₁ ++ Rm))
    (hsm : v₁.SLPathFP Rm Pm) (hrC : Read v₁ Rm (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnm : ∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y →
      ∀ (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value),
        y = .mutBorrow ℓ β₀ β' σ_0 σ u₀ → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω → False)
    (hwv : v₁.toBC.WellFormed D Δ.toBC)
    (hfv : ∃ (Α'' : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins v₁.toBC)
    (hJ : ∀ y' : BC.Ty, BC.Ty.LoanReplaceFP v₁.toBC Pm (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC
        (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) y' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' y' τ₁)
    (hxf : ∀ nd c', Write c P₁ nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC τ₁ →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' P₁) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  set C : Value := .mutBorrow ℓ α₀ α τ_p_0 τ_p w with hCdef
  have hLC := hsm.read_toBC hrC
  obtain ⟨Α0, ins0, hf0⟩ := hfv
  obtain ⟨Α'', ins'', hfC⟩ := hLC.forgettable_m362B hD hwv hf0
  have key : ∀ c', Write c (P₁ ++ Rm)
      (.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p) (some C)) c' →
      ∃ y', Write c P₁ y' c' ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' y'.toBC τ₁ := by
    intro c' hw
    obtain ⟨y, y', hry, hwy, hwv'⟩ := Write.split hw
    cases Read.det hry hr₁
    have hrep := hsm.write_toBC hrC hwy
    have hbto : (Value.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
        (some C)).toBC = .mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p) := by
      simp only [Value.toBC]
    rw [hbto] at hrep
    exact ⟨y', hwv', hJ y'.toBC hrep⟩
  refine Env.ExitWrapDRStepActC_m419I.of_wrapW_m434B hwf hhw hget hcur hQ hrK hP
    (hr₁.append hrC) ⟨Α'', ins'', by simpa only [C, Value.toBC] using hfC⟩ (fun c' hw => ?_)
    (fun c' hw => ?_)
  · obtain ⟨y', hwy, hs⟩ := key c' hw
    exact hcong.rebuild hwy hs
  · obtain ⟨y', hwy, hs⟩ := key c' hw
    exact (hxf y' c' hwy hs).extendNA_m434B hr₁ hnm

/-- **WRAP-MB in an activated content** (round m434B; m362B's `Env.wrapViaMB_coreJ_m410I` for an
    ARB's content, closing m421C's ⊥-stop, crate SB): the lockstep of the stored typing reaches a
    node `v₁` whose image is forget-shaped (`BC.SubtypeTF.ForgetShape_m434B`: a `⊥`, a Dead-Right
    borrow, under loan-Right / RightForget layers); the first mutable borrow `C` below `v₁` on the
    subject's path (an `SLPathFP` segment crossing no mutable borrow) is wrapped by `W`. `C` is
    forgettable (descended from `v₁`'s forgettability, index-free); the written `v₁` is still
    forgettable in every context (`BC.Forgettable.replace_m361I`) and compatible, so the
    forget-shaped typing re-checks it (`ForgetShape.replace`); the crossing facts above `v₁` come
    from DEAD-GOOD (`hxf`), the segment below crosses no mutable borrow
    (`Env.ArbContentXF_m431B.extend_m434B`). -/
theorem Env.ExitWrapDRStepActC_m419I.of_wrapMB_m434B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {P₁ Rm : PathElems} {Α' : BC.LftSet}
    {τ₁ : BC.Ty} {v₁ : Value} {Pm : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c))
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c
      (.mutBorrow β τ_f τ_p₁) P₁ Α' τ₁)
    (hr₁ : Read c P₁ v₁) (hP : c.LoanSpineAlong false (P₁ ++ Rm))
    (hsm : v₁.SLPathFP Rm Pm) (hrC : Read v₁ Rm (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hpre : ∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y → ¬ y.IsMB_m434B)
    (hwv : v₁.toBC.WellFormed D Δ.toBC)
    (hFS : BC.SubtypeTF.ForgetShape_m434B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hxf : ∀ nd c', Write c P₁ nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC τ₁ →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' P₁) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hwC := ((hsm.read_toBC hrC).wellFormed hwv)
  have hwM : (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
    simpa only [Value.toBC] using hwC
  have hwτ : τ_p.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutBorrow_iff.mp hwM).2.1
  have hwTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.refl, .bot rfl hwτ, .bot rfl hwτ,
      by simp [BC.LftVar.ClosedIn]⟩
  refine Env.ExitWrapDRStepActC_m419I.of_wrapSeg_m434B hwf hhw hget hcur hQ hrK hcong hr₁ hP hsm
    hrC hpre hwv hFS.forg (fun Pm' y' _ hnmb hrep => ?_) hxf
  have hcomp : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC
      (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) := by
    simpa only [Value.toBC] using
      BC.Compat.wImg_m434B (a := α) (BC.Ty.WellFormed.mutBorrow_iff.mp hwM).1
  obtain ⟨-, hcy⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrep hwv hwTb hcomp
  exact hFS.replace y' (fun Γ' Α ins hf => BC.Forgettable.replace_m361I hD
    (fun Α ins => BC.Forgettable.wImg_m434B _ Γ' Α ins) hrep hwv hnmb hf) hcy

/-- Proof-only (round m434B): **an anchored view**: every non-hidden lifetime below `a` in `Γ^Ω` is
    dead (true of a view that is `∅` or hidden-unprotected: the anchor lemma
    `Env.anchorDead_m431B`). -/
def Env.AnchorV_m434B (Γ : BC.LftCtx) (Ω : Env) (a : Option Lifetime) : Prop :=
  ∀ γ : Option Lifetime, BC.LftLe (Env.hctx Γ Ω) γ a → (∀ g, γ = some g → g ∉ Ω.hidden) →
    BC.LftDead (Env.hctx Γ Ω) γ

theorem Env.AnchorV_m434B.of_viewUnprot {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {a : Option Lifetime}
    (hv : Env.ViewUnprot_m431B Γ Ω a) : Env.AnchorV_m434B Γ Ω a :=
  fun _ hl hγ => Env.anchorDead_m431B hhw hv hl hγ

/-- Proof-only (round m434B): **a mutable borrow with an anchored view**. -/
def Env.AnchoredMB_m434B (Γ : BC.LftCtx) (Ω : Env) (y : Value) : Prop :=
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    y = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ Env.AnchorV_m434B Γ Ω α

/-- Proof-only (round m543A, `reports/bc3-wA-m543.md`; AC-2a / `HtA` of `reports/bc3-wI-m539.md` cp. 2):
    **a hidden lifetime that no fold read at a strict prefix of the position `⟨pos, P₁⟩` hides** (at an
    activated reserved borrow at `P₁`: a hidden lifetime of its stored typing NOT hidden by a fold above
    it). -/
def Env.HidNotAbove_m543A (Ω : Env) (pos : Nat) (P₁ : PathElems) (g : Lifetime) : Prop :=
  g ∈ Ω.hidden ∧ ¬ ∃ (Pf : PathElems) (e : PathElem) (S : PathElems) (Tau : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool), P₁ = Pf ++ e :: S ∧
    EnvRead Ω ⟨pos, Pf⟩ (.adt Tau n false αs τs υs ηs ζ φ) ∧ g ∈ ηs

/-- **An anchored view of a subject outside every fold hiding its chain is anchored for the hidden
    lifetimes not hidden above** (round m543A; m539I's AC-2a argument, `Env.anchorFoldAbove_m431B`
    inlined): a hidden region `g ≤ α ≤ α₀` hidden by a fold above the subject would put the subject
    inside a fold hiding the chain of `α₀`. -/
theorem Env.AnchorV_m434B.above_m543A {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {α : Option Lifetime} {α₀ : Lifetime}
    {pos : Nat} {P₁ T : PathElems} (hanc : Env.AnchorV_m434B Γ Ω α)
    (hle : BC.LftLe (Env.hctx Γ Ω) α (some α₀))
    (hch : ¬ Ω.InsideFoldedHidingChain ⟨pos, P₁ ++ T⟩ α₀) :
    ∀ γ : Option Lifetime, BC.LftLe (Env.hctx Γ Ω) γ α →
      (∀ g, γ = some g → ¬ Env.HidNotAbove_m543A Ω pos P₁ g) → BC.LftDead (Env.hctx Γ Ω) γ := by
  intro γ hγ hn
  by_cases hh : ∃ g, γ = some g ∧ g ∈ Ω.hidden
  · obtain ⟨g, rfl, hg⟩ := hh
    have hab : ∃ (Pf : PathElems) (e : PathElem) (S : PathElems) (Tau : String) (n : Nat)
        (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool), P₁ = Pf ++ e :: S ∧
        EnvRead Ω ⟨pos, Pf⟩ (.adt Tau n false αs τs υs ηs ζ φ) ∧ g ∈ ηs := by
      by_contra hna
      exact hn g rfl ⟨hg, hna⟩
    obtain ⟨Pf, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hrf, hgη⟩ := hab
    refine absurd ⟨⟨pos, Pf⟩, e, S ++ T, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, by simp, hrf, ?_⟩ hch
    rcases Env.hctx_lftLe_hidden_chain hhw (BC.LftLe.trans hγ hle) hg with rfl | hc
    · exact .inl hgη
    · exact .inr ⟨g, hgη, hc⟩
  · exact hanc γ hγ fun g hγg hgh => hh ⟨g, hγg, hgh⟩

/-- **The replacement route at a stop** (round m434B): a forgettable stop `v₁` whose image `τ₁` is
    typed by ANY trans-free derivation; `C` is the first mutable borrow with an ANCHORED view below
    it (the subject `M` at worst), the borrows crossed before it are not anchored (hence not
    hidden-unprotected: no crossing fact) and their promises name no hidden lifetime. `W` replaces
    `C` inside the typing and the forgettabilities (`BC.SubtypeTF.replaceWF_m434B`) and `C` is
    wrapped (`of_wrapSegA_m434B`). Closes the RightForget stops over a non-forget typing in the
    killed context. -/
theorem Env.ExitWrapDRStepActC_m419I.of_wrapReplA_m434B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {P₁ Rm : PathElems} {Α' : BC.LftSet}
    {τ₁ : BC.Ty} {v₁ : Value} {Pm : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c))
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c
      (.mutBorrow β τ_f τ_p₁) P₁ Α' τ₁)
    (hr₁ : Read c P₁ v₁) (hP : c.LoanSpineAlong false (P₁ ++ Rm))
    (hsm : v₁.SLPathFP Rm Pm) (hrC : Read v₁ Rm (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnm : ∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y →
      ∀ (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value),
        y = .mutBorrow ℓ β₀ β' σ_0 σ u₀ → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω → False)
    (hwv : v₁.toBC.WellFormed D Δ.toBC)
    (hfv : ∃ (Α'' : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins v₁.toBC)
    (hPr : BC.Ty.PromOK_m434B (fun g => g ∈ Ω.hidden) v₁.toBC Pm)
    (hs₁ : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hwτ₁ : τ₁.WellFormed D Δ.toBC) (hH : ∀ g ∈ τ₁.lifetimes, g ∉ Ω.hidden)
    (hanc : Env.AnchorV_m434B Γ Ω α)
    (hxf : ∀ nd c', Write c P₁ nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC τ₁ →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' P₁) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hwC := ((hsm.read_toBC hrC).wellFormed hwv)
  have hwM : (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
    simpa only [Value.toBC] using hwC
  refine Env.ExitWrapDRStepActC_m419I.of_wrapSegA_m434B hwf hhw hget hcur hQ hrK hcong hr₁ hP hsm
    hrC hnm hwv hfv (fun y' hrep => ?_) hxf
  have hrep' : BC.Ty.LoanReplaceFP v₁.toBC Pm (.mutBorrow α τ_p w.toBC)
      (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) y' := by
    simpa only [Value.toBC] using hrep
  exact (BC.SubtypeTF.replaceWF_m434B (H := fun g => g ∈ Ω.hidden) hD hwM hanc (Pm.length + 1) Pm
    (Nat.lt_succ_self _)).1 .refl hwv hwτ₁ hH hrep' hPr hs₁

/-- **An AWc step at a mutable borrow with an anchored view whose image is a RightForget / shared
    Dead-Right layer** (round m434B): `W` types the image (`BC.SubtypeTF.wImage_m434B`, the
    RightForget premise in the killed context through the anchor), the borrow's forgettability is
    the image rule's premise (`BC.SubtypeTF.topForg_m434B`). Closes RightForget at `M` and at an
    anchored mutable-borrow stop. -/
theorem Env.ExitWrapDRStepActC_m419I.of_wrapTop_m434B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {R : PathElems} {Α' : BC.LftSet} {u : BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c))
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c
      (.mutBorrow β τ_f τ_p₁) R Α' u)
    (hrM : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hs : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u)
    (hnp : BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u)
    (hu : ¬ ∃ (γ : Option Lifetime) (P C : BC.Ty), u = .mutBorrow γ P C) {H : Lifetime → Prop}
    (hanc : ∀ γ : Option Lifetime, BC.LftLe (Env.hctx Γ Ω) γ α → (∀ g, γ = some g → ¬ H g) →
      BC.LftDead (Env.hctx Γ Ω) γ)
    (hτ : ∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, ¬ H g)
    (hxf : ∀ nd c', Write c R nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC u →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' R) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hbw, hwfc, -⟩ := hwfK
  have hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfc
  have hP : c.LoanSpineAlong false R := hcong.loanSpine false
  have hMwf := Value.WellFormed.read_at_spine hrM hcwf (Value.LoanSpineAlong.foldedSpine R hP)
  have hwM : (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
    have h := (hMwf.weak hD).toBCWF
    simpa only [Value.toBC] using h
  obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  have hwT : (BC.Ty.mutBorrow β τ_f τ_p₁).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm, hwf', hwp, hβc⟩
  have hs' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow α τ_p w.toBC) u := by
    simpa only [Value.toBC] using hs
  have hnp' : BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow α τ_p w.toBC) u := by
    simpa only [Value.toBC] using hnp
  have hW := BC.SubtypeTF.wImage_m434B (H := H) hD hwM hanc
    (BC.Ty.peelSize_m431B u + 1) (Nat.lt_succ_self _) .refl (hcong.wellFormed hD hwT)
    (fun g hg => hτ g (hcong.target_lifetimes hg)) hs'
  have hWnd : ∀ nd : Value, nd = .deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC u := by
    rintro nd rfl
    simpa only [Value.toBC] using hW
  exact Env.ExitWrapDRStepActC_m419I.of_wrapW_m434B hwf hhw hget hcur hQ hrK hP hrM
    (BC.SubtypeTF.topForg_m434B hs' hnp' hu)
    (fun c' hw => hcong.rebuild hw (hWnd _ rfl)) (fun c' hw => hxf _ c' hw (hWnd _ rfl))

/-- At a mutable-borrow stop of the lockstep (a target without the lockstep's head, or a loan
    escape) the image is not a mutable-borrow type. -/
theorem Value.stopMB_notMB_m434B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} {e : PathElem} {P : PathElems} {τ₁ : BC.Ty}
    (hv : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).VisibleAlong (e :: P))
    (hst : ¬ Value.DrHead_m301B (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) e τ₁ ∨
      BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC τ₁) :
    ¬ ∃ (γ : Option Lifetime) (P C : BC.Ty), τ₁ = .mutBorrow γ P C := by
  rintro ⟨γ, P', C, rfl⟩
  cases e with
  | deref =>
      rcases hst with h | h
      · exact h (by simp [Value.DrHead_m301B])
      · simp [BC.SubtypeTF.LoanEscape_m301B, Value.toBC] at h
  | _ => simp [Value.VisibleAlong] at hv

/-- Proof-only (round m434B): **`σ` and `τ` have the same head** among the lockstep's congruence
    heads. -/
def BC.Ty.SameHead_m434B : BC.Ty → BC.Ty → Prop
  | .box _, .box _ => True
  | .mutBorrow .., .mutBorrow .. => True
  | .tuple _, .tuple _ => True
  | .cons .., .cons .. => True
  | .mutLoan .., .mutLoan .. => True
  | .shrLoan .., .shrLoan .. => True
  | .resLoan .., .resLoan .. => True
  | .ifThenElse .., .ifThenElse .. => True
  | _, _ => False

/-- Proof-only (round m434B): **a head that no visible node's view has, except a reserved loan's**
    (and a hidden shared loan's, transparent). -/
def BC.Ty.OtherHead_m434B : BC.Ty → Prop
  | .resLoan .. => True
  | .resBorrow .. => True
  | .symbolic .. => True
  | .adt .. => True
  | .lit .. => True
  | .fnPtr .. => True
  | .shrBorrow .. => True
  | .var .. => True
  | .bot .. => True
  | _ => False

/-- Every type has a congruence head or an other head. -/
theorem BC.Ty.sameOrOther_m434B (σ : BC.Ty) : BC.Ty.SameHead_m434B σ σ ∨ BC.Ty.OtherHead_m434B σ := by
  cases σ with
  | box _ | mutBorrow _ _ _ | tuple _ | cons _ _ _ _ | mutLoan _ _ | shrLoan _ _
    | ifThenElse _ _ _ => exact .inl trivial
  | resLoan _ _ _ _ _ | resBorrow _ _ _ _ | symbolic _ _ | adt _ _ _ | lit _ | fnPtr _ _ _ _
    | shrBorrow _ _ | var _ | bot _ => exact .inr trivial

/-- **Inversion of a trans-free typing by the heads** (round m434B): a forget leaf or RightForget
    (forgettability of the source), a loan-Right layer of the target, the same head on both sides,
    a source-side loan rule (SharedLoan-Subsumed / -Dead-Left, MutableLoan-Dead-Left),
    Subtype-Cons-Adt, or a source with another head. -/
theorem BC.SubtypeTF.headInv_m434B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {σ τ : BC.Ty} (h : BC.SubtypeTF D Δ Γ Α σ τ) :
    (∃ (Α' : BC.LftSet) (ins : Bool), BC.Forgettable D Δ Γ Α' ins σ) ∨
    (∃ (α : Option Lifetime) (τ' : BC.Ty), τ = .mutLoan α τ' ∧ BC.SubtypeTF D Δ Γ Α σ τ') ∨
    (∃ (α : Option Lifetime) (τ' : BC.Ty), τ = .shrLoan α τ' ∧
      BC.SubtypeTF D Δ Γ (insert α Α) σ τ') ∨
    (∃ (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Ty), τ = .resLoan α τ_p τ_c β τ_f ∧
      BC.LftDead Γ α ∧ BC.Compat D τ_p τ_c ∧ BC.Compat D τ_c τ_f ∧ τ_p.WellFormed D Δ ∧
      τ_c.WellFormed D Δ ∧ BC.SubtypeTF D Δ Γ Α σ (.mutLoan β τ_f)) ∨
    (∃ (α β : Option Lifetime) (τ_p τ_f : BC.Ty), τ = .resBorrow α τ_p β τ_f ∧
      τ_f.WellFormed D Δ ∧ BC.SubtypeTF D Δ Γ Α σ (.mutBorrow β τ_f τ_p)) ∨
    BC.Ty.SameHead_m434B σ τ ∨
    (∃ (α : Option Lifetime) (σ₀ : BC.Ty), σ = .shrLoan α σ₀ ∧
      ((∃ b ∈ Α, BC.LftLe Γ α b) ∨ BC.LftDead Γ α) ∧ BC.SubtypeTF D Δ Γ Α σ₀ τ) ∨
    (∃ (α : Option Lifetime) (σ₀ : BC.Ty), σ = .mutLoan α σ₀ ∧ BC.LftDead Γ α ∧
      BC.SubtypeTF D Δ Γ Α σ₀ τ) ∨
    (∃ (T : String) (T_d : BC.TypeDecl) (n : Nat) (αs' : List (Option Lifetime))
      (τs τs' υs : List BC.Ty), σ = .cons T n τs υs ∧ τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' ∧
      D.HasTypeDecl T T_d ∧ τs'.length = T_d.typeVars.length ∧
      αs'.length = T_d.lifetimes.length ∧ ∃ (hlenτ : τs.length = τs'.length),
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) ∧
      (∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) ∧ n < T_d.constructors.length ∧
      T_d.ctorExists n = [] ∧ ∃ (hlenυ : υs.length = (T_d.fieldTypes n αs' τs').length),
      ∀ k (hk : k < υs.length), BC.SubtypeTF D Δ Γ Α υs[k] (T_d.fieldTypes n αs' τs')[k]) ∨
    BC.Ty.OtherHead_m434B σ := by
  cases h with
  | refl he =>
      subst he
      rcases BC.Ty.sameOrOther_m434B σ with h | h
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))
  | literalValue h0 _ | symbolicElim h0 _ | symbolicSubtype h0 _ _ | symbolicLeft h0 _
    | shrBorrow h0 _ _ _ | resBorrow h0 _ _ _ _ _ _ | resLoanLeft h0 _ _ _ _ _ _ _
    | resBorrowLeft h0 _ _ | adt h0 _ _ _ _ _ _ _ _ _ | adtStruct _ h0 _ _ _ _ _ _ _ _ _ _ _ _
    | adtStructAdt _ h0 _ _ _ _ _ _ _ _ _ _ _ | fnPtr h0 _ _ =>
      subst h0
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr trivial))))))))
  | ifThenElse h0 h1 _ _ | mutBorrow h0 h1 _ _ _ _ | mutLoan h0 h1 _ _ | shrLoan h0 h1 _ _
    | resLoan h0 h1 _ _ _ _ _ _ | box h0 h1 _ | tuple h0 h1 _ _ | cons h0 h1 _ _ _ _ _ =>
      subst h0 h1
      exact .inr (.inr (.inr (.inr (.inr (.inl trivial)))))
  | bot h0 _ hf _ _ =>
      subst h0
      exact .inl ⟨_, _, hf⟩
  | mutBorrowDeadRight _ _ hf _ _ => exact .inl ⟨_, _, hf⟩
  | shrBorrowDeadRight _ _ hf _ => exact .inl ⟨_, _, hf⟩
  | mutLoanRightForget h0 _ _ hf =>
      subst h0
      exact .inl ⟨_, _, hf⟩
  | mutLoanRight h0 h1 hs =>
      subst h0
      exact .inr (.inl ⟨_, _, h1, hs⟩)
  | shrLoanRight h0 h1 hs =>
      subst h0
      exact .inr (.inr (.inl ⟨_, _, h1, hs⟩))
  | resLoanRight h1 hd hc1 hc2 hs hw1 hw2 =>
      exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, h1, hd, hc1, hc2, hw1, hw2, hs⟩)))
  | resBorrowRight h1 hs hw =>
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, h1, hw, hs⟩))))
  | shrLoanSubsumed h0 h1 hb hle hs =>
      subst h1
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, h0, .inl ⟨_, hb, hle⟩, hs⟩))))))
  | shrLoanDeadLeft h0 h1 hd hs =>
      subst h1
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, h0, .inr hd, hs⟩))))))
  | mutLoanDeadLeft h0 h1 hd hs =>
      subst h1
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, h0, hd, hs⟩)))))))
  | consAdt hlen h0 h1 hT hαlen hlenτ hcomp hwf hn hex hfT hlenυ hall =>
      subst hfT
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, h0, h1, hT,
        hlen, hαlen, hlenτ, hcomp, hwf, hn, hex, hlenυ, hall⟩))))))))

/-- At a node that is not a hidden shared loan, a target with the head of the node's view has the
    lockstep's head. -/
theorem Value.drHead_of_same_m434B {v₁ y₀ : Value} {e : PathElem} {τ₁ : BC.Ty}
    (hch : v₁.visibleChildAt e = some y₀) (hnh : ∀ ℓ α w, v₁ ≠ .shrLoan false ℓ α w)
    (hsame : BC.Ty.SameHead_m434B v₁.toBC τ₁) : Value.DrHead_m301B v₁ e τ₁ := by
  unfold Value.visibleChildAt at hch
  split at hch
  next =>
    cases τ₁ with
    | tuple _ => trivial
    | _ => simp [Value.toBC, BC.Ty.SameHead_m434B] at hsame
  next =>
    cases τ₁ with
    | mutBorrow _ _ _ => trivial
    | _ => simp [Value.toBC, BC.Ty.SameHead_m434B] at hsame
  next =>
    cases τ₁ with
    | mutLoan _ _ => trivial
    | _ => simp [Value.toBC, BC.Ty.SameHead_m434B] at hsame
  next vis ℓ α w =>
    cases vis with
    | false => exact absurd rfl (hnh ℓ α w)
    | true =>
        cases τ₁ with
        | shrLoan _ _ => trivial
        | _ => simp [Value.toBC, BC.Ty.SameHead_m434B] at hsame
  next =>
    cases τ₁ with
    | resLoan _ _ _ _ _ => trivial
    | _ => simp [Value.toBC, BC.Ty.SameHead_m434B] at hsame
  next =>
    cases τ₁ with
    | box _ => trivial
    | _ => simp [Value.toBC, BC.Ty.SameHead_m434B] at hsame
  next =>
    cases τ₁ with
    | cons _ _ _ _ => trivial
    | _ => simp [Value.toBC, BC.Ty.SameHead_m434B] at hsame
  next _ b _ _ _ =>
    cases b with
    | true =>
        cases τ₁ with
        | ifThenElse _ _ _ => trivial
        | _ => simp [Value.toBC, BC.Ty.SameHead_m434B] at hsame
    | false =>
        cases τ₁ with
        | ifThenElse _ _ _ => trivial
        | _ => simp [Value.toBC, BC.Ty.SameHead_m434B] at hsame
  next => cases hch

/-- A visible node whose view is a shared loan is a visible shared loan (round m434B). -/
theorem Value.toBC_shrLoan_vis_m434B {v₁ y₀ : Value} {e : PathElem}
    (hch : v₁.visibleChildAt e = some y₀) (hnh : ∀ ℓ α w, v₁ ≠ .shrLoan false ℓ α w)
    {α : Option Lifetime} {σ₀ : BC.Ty} (h : v₁.toBC = .shrLoan α σ₀) :
    ∃ ℓ, v₁ = .shrLoan true ℓ α y₀ ∧ e = .loan ∧ σ₀ = y₀.toBC := by
  unfold Value.visibleChildAt at hch
  split at hch
  next => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next vis ℓ α' w =>
    cases vis with
    | false => exact absurd rfl (hnh ℓ α' w)
    | true =>
        cases hch
        simp only [Value.toBC, BC.Ty.shrLoan.injEq] at h
        obtain ⟨hα, rfl⟩ := h
        obtain rfl := BC.LftVar.ofOpt_inj_m301B hα
        exact ⟨ℓ, rfl, rfl, rfl⟩
  next => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next _ b _ _ _ =>
    cases b with
    | true => simp [Value.toBC] at h
    | false => simp [Value.toBC] at h
  next => cases hch

/-- A visible node whose view is a mutable loan is a fake mutable loan (round m434B). -/
theorem Value.toBC_mutLoan_vis_m434B {v₁ y₀ : Value} {e : PathElem}
    (hch : v₁.visibleChildAt e = some y₀) (hnh : ∀ ℓ α w, v₁ ≠ .shrLoan false ℓ α w)
    {α : Option Lifetime} {σ₀ : BC.Ty} (h : v₁.toBC = .mutLoan α σ₀) :
    v₁ = .fakeMutLoan α y₀ ∧ e = .loan ∧ σ₀ = y₀.toBC := by
  unfold Value.visibleChildAt at hch
  split at hch
  next => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next α' w =>
    cases hch
    simp only [Value.toBC, BC.Ty.mutLoan.injEq] at h
    obtain ⟨hα, rfl⟩ := h
    obtain rfl := BC.LftVar.ofOpt_inj_m301B hα
    exact ⟨rfl, rfl, rfl⟩
  next vis ℓ α' w =>
    cases vis with
    | false => exact absurd rfl (hnh ℓ α' w)
    | true => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next _ b _ _ _ =>
    cases b with
    | true => simp [Value.toBC] at h
    | false => simp [Value.toBC] at h
  next => cases hch

/-- A visible node whose view is a constructor application is a constructed ADT (round m434B). -/
theorem Value.toBC_cons_vis_m434B {v₁ y₀ : Value} {e : PathElem}
    (hch : v₁.visibleChildAt e = some y₀) (hnh : ∀ ℓ α w, v₁ ≠ .shrLoan false ℓ α w)
    {T : String} {n : Nat} {τs υs : List BC.Ty} (h : v₁.toBC = .cons T n τs υs) :
    ∃ (αs? : Option AdtHeader) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
      (φ : Bool) (i : Nat), v₁ = .adt T n true αs? τs vs ηs ζ φ ∧ e = .field i ∧
      vs[i]? = some y₀ ∧ υs = vs.map Value.toBC := by
  unfold Value.visibleChildAt at hch
  split at hch
  next => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next vis ℓ α' w =>
    cases vis with
    | false => exact absurd rfl (hnh ℓ α' w)
    | true => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next => simp [Value.toBC] at h
  next T' n' αs? τs' vs ηs ζ φ i =>
    simp only [Value.toBC, BC.Ty.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨αs?, vs, ηs, ζ, φ, i, rfl, rfl, hch, rfl⟩
  next _ b _ _ _ =>
    cases b with
    | true => simp [Value.toBC] at h
    | false => simp [Value.toBC] at h
  next => cases hch

/-- A visible node whose view has none of the lockstep's heads is a reserved loan with a current
    (round m434B). -/
theorem Value.toBC_other_vis_m434B {v₁ y₀ : Value} {e : PathElem}
    (hch : v₁.visibleChildAt e = some y₀) (hnh : ∀ ℓ α w, v₁ ≠ .shrLoan false ℓ α w)
    (h : BC.Ty.OtherHead_m434B v₁.toBC) : v₁.IsRLt_m434B := by
  unfold Value.visibleChildAt at hch
  split at hch
  next => simp [Value.toBC, BC.Ty.OtherHead_m434B] at h
  next => simp [Value.toBC, BC.Ty.OtherHead_m434B] at h
  next => simp [Value.toBC, BC.Ty.OtherHead_m434B] at h
  next vis ℓ α' w =>
    cases vis with
    | false => exact absurd rfl (hnh ℓ α' w)
    | true => simp [Value.toBC, BC.Ty.OtherHead_m434B] at h
  next => exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  next => simp [Value.toBC, BC.Ty.OtherHead_m434B] at h
  next => simp [Value.toBC, BC.Ty.OtherHead_m434B] at h
  next _ b _ _ _ =>
    cases b with
    | true => simp [Value.toBC, BC.Ty.OtherHead_m434B] at h
    | false => simp [Value.toBC, BC.Ty.OtherHead_m434B] at h
  next => cases hch

/-- **Every stop of the lockstep that is not a reserved loan with a current is forgettable**
    (round m434B): at a visible node `v₁` (image `τ₁` maximally peeled, without the lockstep's head
    or with a loan escape, no joint continuing it), the typing `v₁.toBC ≤ τ₁` is a forget leaf or
    a RightForget layer (`BC.SubtypeTF.headInv_m434B`): a loan-Right layer would be peeled, the
    head of `v₁`'s view would make it a lockstep step, and a source-side loan rule or
    Subtype-Cons-Adt would be a joint. -/
theorem Value.stopForg_m434B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α' : BC.LftSet} {v₁ y₀ : Value}
    {e : PathElem} {τ₁ : BC.Ty} (hch : v₁.visibleChildAt e = some y₀)
    (hs₁ : BC.SubtypeTF D Δ Γ Α' v₁.toBC τ₁) (hnp : BC.Ty.NoPeel_m431B D Δ Γ Α' v₁.toBC τ₁)
    (hst : ¬ Value.DrHead_m301B v₁ e τ₁ ∨ BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α' v₁.toBC τ₁)
    (hnj : ¬ ∃ (y₀ : Value) (u₂ : BC.Ty), v₁.childAt e = some y₀ ∧
      Value.JointR_m434B D Δ Γ Α' v₁ τ₁ e u₂ ∧ BC.SubtypeTF D Δ Γ Α' y₀.toBC u₂)
    (hrl : ¬ v₁.IsRLt_m434B) :
    ∃ (Α'' : BC.LftSet) (ins : Bool), BC.Forgettable D Δ Γ Α'' ins v₁.toBC := by
  have hchild := Value.childAt_of_visibleChildAt hch
  by_cases hhid : ∃ ℓ α w, v₁ = .shrLoan false ℓ α w
  · obtain ⟨ℓ, α, w, rfl⟩ := hhid
    cases e with
    | loan =>
        simp only [Value.visibleChildAt, Option.some.injEq] at hch
        subst hch
        exact absurd ⟨w, _, hchild, .shrHid, by simpa [Value.toBC] using hs₁⟩ hnj
    | _ => simp [Value.visibleChildAt] at hch
  have hnh : ∀ ℓ α w, v₁ ≠ .shrLoan false ℓ α w := fun ℓ α w he => hhid ⟨ℓ, α, w, he⟩
  have hshr : ∀ (α : Option Lifetime) (σ₀ : BC.Ty), v₁.toBC = .shrLoan α σ₀ →
      ((∃ b ∈ Α', BC.LftLe Γ α b) ∨ BC.LftDead Γ α) → BC.SubtypeTF D Δ Γ Α' σ₀ τ₁ → False := by
    intro α σ₀ h0 hside hs
    obtain ⟨ℓ, rfl, rfl, rfl⟩ := Value.toBC_shrLoan_vis_m434B hch hnh h0
    exact hnj ⟨y₀, _, hchild, .shrSrc hside, hs⟩
  have hfml : ∀ (α : Option Lifetime) (σ₀ : BC.Ty), v₁.toBC = .mutLoan α σ₀ → BC.LftDead Γ α →
      BC.SubtypeTF D Δ Γ Α' σ₀ τ₁ → False := by
    intro α σ₀ h0 hd hs
    obtain ⟨rfl, rfl, rfl⟩ := Value.toBC_mutLoan_vis_m434B hch hnh h0
    exact hnj ⟨y₀, _, hchild, .fmlDead hd, hs⟩
  have hLE : BC.Ty.SameHead_m434B v₁.toBC τ₁ →
      BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α' v₁.toBC τ₁ →
      ∃ (Α'' : BC.LftSet) (ins : Bool), BC.Forgettable D Δ Γ Α'' ins v₁.toBC := by
    intro hsame hle
    rcases hle with ⟨α, σ₀, h0, hd, hs⟩ | ⟨α, τ₀, h1, hs | ⟨-, hf⟩⟩ |
        ⟨α, β, τp, τc, τf, e', h0, -⟩ | ⟨α, β, τp, τc, τf, h1, -, -⟩ |
        ⟨α, σ₀, β, τ₀, h0, h1, ⟨b, hb, hle, hs⟩ | ⟨hd, hs⟩ | ⟨β', rfl, hs⟩⟩
    · exact (hfml α σ₀ h0 hd hs).elim
    · exact absurd hs (hnp.1 α τ₀ h1)
    · exact ⟨_, _, hf⟩
    · exact absurd (Value.toBC_other_vis_m434B hch hnh (by rw [h0]; trivial)) hrl
    · subst h1
      have ho : BC.Ty.OtherHead_m434B v₁.toBC := by
        revert hsame
        generalize v₁.toBC = σ
        intro hsame
        cases σ with
        | resLoan _ _ _ _ _ => trivial
        | _ => simp [BC.Ty.SameHead_m434B] at hsame
      exact absurd (Value.toBC_other_vis_m434B hch hnh ho) hrl
    · exact (hshr α σ₀ h0 (.inl ⟨b, hb, hle⟩) hs).elim
    · exact (hshr α σ₀ h0 (.inr hd) hs).elim
    · exact absurd hs (hnp.2.1 β' τ₀ h1)
  rcases BC.SubtypeTF.headInv_m434B hs₁ with hf | ⟨α, τ', h1, hs⟩ | ⟨α, τ', h1, hs⟩ |
      ⟨α, β, τp, τc, τf, h1, hd, hc1, hc2, hw1, hw2, hs⟩ | ⟨α, β, τp, τf, h1, hw, hs⟩ | hsame |
      ⟨α, σ₀, h0, hside, hs⟩ | ⟨α, σ₀, h0, hd, hs⟩ |
      ⟨T, T_d, n, αs', τs, τs', υs, h0, h1, hT, hlen, hαlen, hlenτ, hcomp, hwf, hn, hex, hlenυ,
        hall⟩ | hoth
  · exact hf
  · exact absurd hs (hnp.1 α τ' h1)
  · exact absurd hs (hnp.2.1 α τ' h1)
  · exact absurd ⟨hd, hc1, hc2, hw1, hw2, hs⟩ (hnp.2.2.1 α β τp τc τf h1)
  · exact absurd ⟨hw, hs⟩ (hnp.2.2.2 α β τp τf h1)
  · rcases hst with hd | hle
    · exact absurd (Value.drHead_of_same_m434B hch hnh hsame) hd
    · exact hLE hsame hle
  · exact (hshr α σ₀ h0 hside hs).elim
  · exact (hfml α σ₀ h0 hd hs).elim
  · obtain ⟨αs?, vs, ηs, ζ, φ, i, rfl, rfl, hvi, rfl⟩ := Value.toBC_cons_vis_m434B hch hnh h0
    subst h1
    have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
    have hvi' : vs[i] = y₀ := (List.getElem?_eq_some_iff.mp hvi).2
    have hlenυ' : vs.length = (T_d.fieldTypes n αs' τs').length := by simpa using hlenυ
    have hi' : i < (T_d.fieldTypes n αs' τs').length := hlenυ' ▸ hi
    have hci := hall i (by simpa using hi)
    simp only [List.getElem_map, hvi'] at hci
    exact absurd ⟨y₀, _, hchild, .consAdt hT hlen hαlen hlenτ hcomp hwf hn hex hlenυ'
      (List.getElem?_eq_getElem hi') (fun j hj _ _ => by
        have h := hall j (by simpa using hj)
        simpa using h), hci⟩ hnj
  · exact absurd (Value.toBC_other_vis_m434B hch hnh hoth) hrl

/-- **Inversion of a trans-free typing by the heads, the forgetting heads split** (round m519A;
    `BC.SubtypeTF.headInv_m434B` with its first disjunct refined): a forget-shaped leaf
    (`BC.SubtypeTF.ForgetShape_m434B`: Subtype-Bot, the two Dead-Right rules) or a RightForget head
    (`BC.Ty.RFHead_m519A`), a loan-Right layer of the target, the same head on both sides,
    a source-side loan rule (SharedLoan-Subsumed / -Dead-Left, MutableLoan-Dead-Left),
    Subtype-Cons-Adt, or a source with another head. -/
theorem BC.SubtypeTF.headInvF_m519A {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {σ τ : BC.Ty} (h : BC.SubtypeTF D Δ Γ Α σ τ) :
    (BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α σ τ ∨ BC.Ty.RFHead_m519A D Δ Γ Α σ τ) ∨
    (∃ (α : Option Lifetime) (τ' : BC.Ty), τ = .mutLoan α τ' ∧ BC.SubtypeTF D Δ Γ Α σ τ') ∨
    (∃ (α : Option Lifetime) (τ' : BC.Ty), τ = .shrLoan α τ' ∧
      BC.SubtypeTF D Δ Γ (insert α Α) σ τ') ∨
    (∃ (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Ty), τ = .resLoan α τ_p τ_c β τ_f ∧
      BC.LftDead Γ α ∧ BC.Compat D τ_p τ_c ∧ BC.Compat D τ_c τ_f ∧ τ_p.WellFormed D Δ ∧
      τ_c.WellFormed D Δ ∧ BC.SubtypeTF D Δ Γ Α σ (.mutLoan β τ_f)) ∨
    (∃ (α β : Option Lifetime) (τ_p τ_f : BC.Ty), τ = .resBorrow α τ_p β τ_f ∧
      τ_f.WellFormed D Δ ∧ BC.SubtypeTF D Δ Γ Α σ (.mutBorrow β τ_f τ_p)) ∨
    BC.Ty.SameHead_m434B σ τ ∨
    (∃ (α : Option Lifetime) (σ₀ : BC.Ty), σ = .shrLoan α σ₀ ∧
      ((∃ b ∈ Α, BC.LftLe Γ α b) ∨ BC.LftDead Γ α) ∧ BC.SubtypeTF D Δ Γ Α σ₀ τ) ∨
    (∃ (α : Option Lifetime) (σ₀ : BC.Ty), σ = .mutLoan α σ₀ ∧ BC.LftDead Γ α ∧
      BC.SubtypeTF D Δ Γ Α σ₀ τ) ∨
    (∃ (T : String) (T_d : BC.TypeDecl) (n : Nat) (αs' : List (Option Lifetime))
      (τs τs' υs : List BC.Ty), σ = .cons T n τs υs ∧ τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' ∧
      D.HasTypeDecl T T_d ∧ τs'.length = T_d.typeVars.length ∧
      αs'.length = T_d.lifetimes.length ∧ ∃ (hlenτ : τs.length = τs'.length),
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) ∧
      (∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) ∧ n < T_d.constructors.length ∧
      T_d.ctorExists n = [] ∧ ∃ (hlenυ : υs.length = (T_d.fieldTypes n αs' τs').length),
      ∀ k (hk : k < υs.length), BC.SubtypeTF D Δ Γ Α υs[k] (T_d.fieldTypes n αs' τs')[k]) ∨
    BC.Ty.OtherHead_m434B σ := by
  cases h with
  | refl he =>
      subst he
      rcases BC.Ty.sameOrOther_m434B σ with h | h
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))
  | literalValue h0 _ | symbolicElim h0 _ | symbolicSubtype h0 _ _ | symbolicLeft h0 _
    | shrBorrow h0 _ _ _ | resBorrow h0 _ _ _ _ _ _ | resLoanLeft h0 _ _ _ _ _ _ _
    | resBorrowLeft h0 _ _ | adt h0 _ _ _ _ _ _ _ _ _ | adtStruct _ h0 _ _ _ _ _ _ _ _ _ _ _ _
    | adtStructAdt _ h0 _ _ _ _ _ _ _ _ _ _ _ | fnPtr h0 _ _ =>
      subst h0
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr trivial))))))))
  | ifThenElse h0 h1 _ _ | mutBorrow h0 h1 _ _ _ _ | mutLoan h0 h1 _ _ | shrLoan h0 h1 _ _
    | resLoan h0 h1 _ _ _ _ _ _ | box h0 h1 _ | tuple h0 h1 _ _ | cons h0 h1 _ _ _ _ _ =>
      subst h0 h1
      exact .inr (.inr (.inr (.inr (.inr (.inl trivial)))))
  | bot h0 h1 hf hcb hwb =>
      subst h0 h1
      exact .inl (.inl (.bot hf hcb hwb))
  | mutBorrowDeadRight h1 hd hf hpc hcm =>
      subst h1
      exact .inl (.inl (.mutDR hd hf hpc hcm))
  | shrBorrowDeadRight h1 hd hf hcm =>
      subst h1
      exact .inl (.inl (.shrDR hd hf hcm))
  | mutLoanRightForget h0 h1 hk hf =>
      subst h0
      exact .inl (.inr ⟨_, _, h1, hk, hf⟩)
  | mutLoanRight h0 h1 hs =>
      subst h0
      exact .inr (.inl ⟨_, _, h1, hs⟩)
  | shrLoanRight h0 h1 hs =>
      subst h0
      exact .inr (.inr (.inl ⟨_, _, h1, hs⟩))
  | resLoanRight h1 hd hc1 hc2 hs hw1 hw2 =>
      exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, h1, hd, hc1, hc2, hw1, hw2, hs⟩)))
  | resBorrowRight h1 hs hw =>
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, h1, hw, hs⟩))))
  | shrLoanSubsumed h0 h1 hb hle hs =>
      subst h1
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, h0, .inl ⟨_, hb, hle⟩, hs⟩))))))
  | shrLoanDeadLeft h0 h1 hd hs =>
      subst h1
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, h0, .inr hd, hs⟩))))))
  | mutLoanDeadLeft h0 h1 hd hs =>
      subst h1
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, h0, hd, hs⟩)))))))
  | consAdt hlen h0 h1 hT hαlen hlenτ hcomp hwf hn hex hfT hlenυ hall =>
      subst hfT
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, h0, h1, hT,
        hlen, hαlen, hlenτ, hcomp, hwf, hn, hex, hlenυ, hall⟩))))))))

/-- **Every stop of the lockstep that is not a reserved loan with a current is forget-shaped or has a
    RightForget head** (round m519A; `Value.stopForg_m434B` with the forgetting heads split by
    `BC.SubtypeTF.headInvF_m519A`): at a visible node `v₁` (image `τ₁` maximally peeled, without the lockstep's head
    or with a loan escape, no joint continuing it), the typing `v₁.toBC ≤ τ₁` is a forget leaf or
    a RightForget layer (`BC.SubtypeTF.headInv_m434B`): a loan-Right layer would be peeled, the
    head of `v₁`'s view would make it a lockstep step, and a source-side loan rule or
    Subtype-Cons-Adt would be a joint. -/
theorem Value.stopShape_m519A {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α' : BC.LftSet} {v₁ y₀ : Value}
    {e : PathElem} {τ₁ : BC.Ty} (hch : v₁.visibleChildAt e = some y₀)
    (hs₁ : BC.SubtypeTF D Δ Γ Α' v₁.toBC τ₁) (hnp : BC.Ty.NoPeel_m431B D Δ Γ Α' v₁.toBC τ₁)
    (hst : ¬ Value.DrHead_m301B v₁ e τ₁ ∨ BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α' v₁.toBC τ₁)
    (hnj : ¬ ∃ (y₀ : Value) (u₂ : BC.Ty), v₁.childAt e = some y₀ ∧
      Value.JointR_m434B D Δ Γ Α' v₁ τ₁ e u₂ ∧ BC.SubtypeTF D Δ Γ Α' y₀.toBC u₂)
    (hrl : ¬ v₁.IsRLt_m434B) :
    BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α' v₁.toBC τ₁ ∨ BC.Ty.RFHead_m519A D Δ Γ Α' v₁.toBC τ₁ := by
  have hchild := Value.childAt_of_visibleChildAt hch
  by_cases hhid : ∃ ℓ α w, v₁ = .shrLoan false ℓ α w
  · obtain ⟨ℓ, α, w, rfl⟩ := hhid
    cases e with
    | loan =>
        simp only [Value.visibleChildAt, Option.some.injEq] at hch
        subst hch
        exact absurd ⟨w, _, hchild, .shrHid, by simpa [Value.toBC] using hs₁⟩ hnj
    | _ => simp [Value.visibleChildAt] at hch
  have hnh : ∀ ℓ α w, v₁ ≠ .shrLoan false ℓ α w := fun ℓ α w he => hhid ⟨ℓ, α, w, he⟩
  have hshr : ∀ (α : Option Lifetime) (σ₀ : BC.Ty), v₁.toBC = .shrLoan α σ₀ →
      ((∃ b ∈ Α', BC.LftLe Γ α b) ∨ BC.LftDead Γ α) → BC.SubtypeTF D Δ Γ Α' σ₀ τ₁ → False := by
    intro α σ₀ h0 hside hs
    obtain ⟨ℓ, rfl, rfl, rfl⟩ := Value.toBC_shrLoan_vis_m434B hch hnh h0
    exact hnj ⟨y₀, _, hchild, .shrSrc hside, hs⟩
  have hfml : ∀ (α : Option Lifetime) (σ₀ : BC.Ty), v₁.toBC = .mutLoan α σ₀ → BC.LftDead Γ α →
      BC.SubtypeTF D Δ Γ Α' σ₀ τ₁ → False := by
    intro α σ₀ h0 hd hs
    obtain ⟨rfl, rfl, rfl⟩ := Value.toBC_mutLoan_vis_m434B hch hnh h0
    exact hnj ⟨y₀, _, hchild, .fmlDead hd, hs⟩
  have hLE : BC.Ty.SameHead_m434B v₁.toBC τ₁ →
      BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α' v₁.toBC τ₁ →
      BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α' v₁.toBC τ₁ ∨
        BC.Ty.RFHead_m519A D Δ Γ Α' v₁.toBC τ₁ := by
    intro hsame hle
    rcases hle with ⟨α, σ₀, h0, hd, hs⟩ | ⟨α, τ₀, h1, hs | ⟨hk, hf⟩⟩ |
        ⟨α, β, τp, τc, τf, e', h0, -⟩ | ⟨α, β, τp, τc, τf, h1, -, -⟩ |
        ⟨α, σ₀, β, τ₀, h0, h1, ⟨b, hb, hle, hs⟩ | ⟨hd, hs⟩ | ⟨β', rfl, hs⟩⟩
    · exact (hfml α σ₀ h0 hd hs).elim
    · exact absurd hs (hnp.1 α τ₀ h1)
    · exact .inr ⟨α, τ₀, h1, hk, hf⟩
    · exact absurd (Value.toBC_other_vis_m434B hch hnh (by rw [h0]; trivial)) hrl
    · subst h1
      have ho : BC.Ty.OtherHead_m434B v₁.toBC := by
        revert hsame
        generalize v₁.toBC = σ
        intro hsame
        cases σ with
        | resLoan _ _ _ _ _ => trivial
        | _ => simp [BC.Ty.SameHead_m434B] at hsame
      exact absurd (Value.toBC_other_vis_m434B hch hnh ho) hrl
    · exact (hshr α σ₀ h0 (.inl ⟨b, hb, hle⟩) hs).elim
    · exact (hshr α σ₀ h0 (.inr hd) hs).elim
    · exact absurd hs (hnp.2.1 β' τ₀ h1)
  rcases BC.SubtypeTF.headInvF_m519A hs₁ with hf | ⟨α, τ', h1, hs⟩ | ⟨α, τ', h1, hs⟩ |
      ⟨α, β, τp, τc, τf, h1, hd, hc1, hc2, hw1, hw2, hs⟩ | ⟨α, β, τp, τf, h1, hw, hs⟩ | hsame |
      ⟨α, σ₀, h0, hside, hs⟩ | ⟨α, σ₀, h0, hd, hs⟩ |
      ⟨T, T_d, n, αs', τs, τs', υs, h0, h1, hT, hlen, hαlen, hlenτ, hcomp, hwf, hn, hex, hlenυ,
        hall⟩ | hoth
  · exact hf
  · exact absurd hs (hnp.1 α τ' h1)
  · exact absurd hs (hnp.2.1 α τ' h1)
  · exact absurd ⟨hd, hc1, hc2, hw1, hw2, hs⟩ (hnp.2.2.1 α β τp τc τf h1)
  · exact absurd ⟨hw, hs⟩ (hnp.2.2.2 α β τp τf h1)
  · rcases hst with hd | hle
    · exact absurd (Value.drHead_of_same_m434B hch hnh hsame) hd
    · exact hLE hsame hle
  · exact (hshr α σ₀ h0 hside hs).elim
  · exact (hfml α σ₀ h0 hd hs).elim
  · obtain ⟨αs?, vs, ηs, ζ, φ, i, rfl, rfl, hvi, rfl⟩ := Value.toBC_cons_vis_m434B hch hnh h0
    subst h1
    have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
    have hvi' : vs[i] = y₀ := (List.getElem?_eq_some_iff.mp hvi).2
    have hlenυ' : vs.length = (T_d.fieldTypes n αs' τs').length := by simpa using hlenυ
    have hi' : i < (T_d.fieldTypes n αs' τs').length := hlenυ' ▸ hi
    have hci := hall i (by simpa using hi)
    simp only [List.getElem_map, hvi'] at hci
    exact absurd ⟨y₀, _, hchild, .consAdt hT hlen hαlen hlenτ hcomp hwf hn hex hlenυ'
      (List.getElem?_eq_getElem hi') (fun j hj _ _ => by
        have h := hall j (by simpa using hj)
        simpa using h), hci⟩ hnj
  · exact absurd (Value.toBC_other_vis_m434B hch hnh hoth) hrl

/-! ### Round m458B: the reservation leaves at a stop (DEMOTE, WRAP-V-RES) -/

/-- (round m458B) **A visible path whose strict prefixes read no mutable borrow and no reserved
    loan with a current is an `SLPathFP` path.** -/
theorem Value.VisibleAlong.slPathFP_m458B :
    ∀ (R : PathElems) {N : Value}, N.VisibleAlong R →
      (∀ X S y, R = X ++ S → S ≠ [] → Read N X y → ¬ y.IsMB_m434B ∧ ¬ y.IsRLt_m434B) →
      ∃ Pm, N.SLPathFP R Pm
  | [], _, _, _ => ⟨[], .nil⟩
  | e :: R, N, hv, hpre => by
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      have hch := Value.childAt_of_visibleChildAt hc
      obtain ⟨hmb, hrl⟩ := hpre [] (e :: R) N rfl (List.cons_ne_nil _ _) (.base rfl rfl)
      obtain ⟨Pm, hPm⟩ := Value.VisibleAlong.slPathFP_m458B R hcv fun X S y hX hS hy =>
        hpre (e :: X) S y (by simp [hX]) hS (Read.cons_iff.mpr ⟨c, hch, hy⟩)
      exact Value.SLPathFP.consVis_m434B hc hmb hrl hPm

/-- (round m458B) **An `SLPathFP` path whose strict prefixes read no mutable borrow crosses no
    mutable borrow in the BC view** (`Value.SLPathFP.firstMB_m362B`'s no-crossing clause, for a
    path ending anywhere). -/
theorem Value.SLPathFP.noMB_m458B {N : Value} {R : PathElems} {P : BC.PathElems}
    (h : N.SLPathFP R P) :
    (∀ X S y, R = X ++ S → S ≠ [] → Read N X y → ¬ y.IsMB_m434B) →
    ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c : BC.Ty),
      P = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c) := by
  induction h with
  | nil =>
      intro _ R₁' R₂' a p c hP
      simp at hP
  | @mutBorrow ℓ α₀ α τ_p_0 τ_p v P P' _ _ =>
      intro hpre
      exact absurd ⟨_, _, _, _, _, _, rfl⟩
        (hpre [] (.deref :: P) _ rfl (List.cons_ne_nil _ _) (.base rfl rfl))
  | box _ ih =>
      intro hpre
      simp only [Value.toBC]
      exact BC.noMbCons_m458B (fun _ _ _ he => by cases he)
        (fun hl => by cases hl with | box hl => exact hl)
        (ih fun X S y hX hS hy => hpre (.deref :: X) S y (by simp [hX]) hS
          (Read.cons_iff.mpr ⟨_, rfl, hy⟩))
  | @tuple vs i₀ v₀ P₀ P₀' hget _ ih =>
      intro hpre
      simp only [Value.toBC]
      exact BC.noMbCons_m458B (fun _ _ _ he => by cases he)
        (fun hl => by
          cases hl with
          | tuple hg hl =>
              rw [List.getElem?_map, hget] at hg
              cases hg
              exact hl)
        (ih fun X S y hX hS hy => hpre (.field i₀ :: X) S y (by simp [hX]) hS
          (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hy⟩))
  | @adt T₀ n₀ hdr₀ τs₀ vs ηs₀ ζ₀ φ₀ i₀ v₀ P₀ P₀' hget _ ih =>
      intro hpre
      simp only [Value.toBC]
      exact BC.noMbCons_m458B (fun _ _ _ he => by cases he)
        (fun hl => by
          cases hl with
          | cons hg hl =>
              rw [List.getElem?_map, hget] at hg
              cases hg
              exact hl)
        (ih fun X S y hX hS hy => hpre (.field i₀ :: X) S y (by simp [hX]) hS
          (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hy⟩))
  | fakeMutLoan _ ih =>
      intro hpre
      simp only [Value.toBC]
      exact BC.noMbCons_m458B (fun _ _ _ he => by cases he)
        (fun hl => by cases hl with | mutLoan hl => exact hl)
        (ih fun X S y hX hS hy => hpre (.loan :: X) S y (by simp [hX]) hS
          (Read.cons_iff.mpr ⟨_, rfl, hy⟩))
  | shrLoanVis _ ih =>
      intro hpre
      simp only [Value.toBC]
      exact BC.noMbCons_m458B (fun _ _ _ he => by cases he)
        (fun hl => by cases hl with | shrLoan hl => exact hl)
        (ih fun X S y hX hS hy => hpre (.loan :: X) S y (by simp [hX]) hS
          (Read.cons_iff.mpr ⟨_, rfl, hy⟩))
  | shrLoanHid _ ih =>
      intro hpre
      simpa only [Value.toBC] using
        ih fun X S y hX hS hy => hpre (.loan :: X) S y (by simp [hX]) hS
          (Read.cons_iff.mpr ⟨_, rfl, hy⟩)
  | iteT _ ih =>
      intro hpre
      simp only [Value.toBC, if_true]
      exact BC.noMbCons_m458B (fun _ _ _ he => by cases he)
        (fun hl => by cases hl with | ite0 hl => exact hl)
        (ih fun X S y hX hS hy => hpre (.ifThenElse :: X) S y (by simp [hX]) hS
          (Read.cons_iff.mpr ⟨_, rfl, hy⟩))
  | iteF _ ih =>
      intro hpre
      simp only [Value.toBC, Bool.false_eq_true, if_false]
      exact BC.noMbCons_m458B (fun _ _ _ he => by cases he)
        (fun hl => by cases hl with | ite1 hl => exact hl)
        (ih fun X S y hX hS hy => hpre (.ifThenElse :: X) S y (by simp [hX]) hS
          (Read.cons_iff.mpr ⟨_, rfl, hy⟩))

/-- **WRAP-V-RES self-typed under a RightForget head** (round m519A, AC-3 / AC-5 of the row
    `arbCurStep_m323I`, `Cleanup/ArbRF519.lean`): at a stop `v₁` of the lockstep typed by
    Subtype-MutableLoan-RightForget at `α_t` (a RightForget head, `BC.Ty.RFHead_m519A`), with a live
    reservation `C` below it (at `Rm`, the empty path included) along a forgettability-transparent
    path crossing no mutable borrow and no other live reservation, an AWc step writes
    `VML(α_t, α_t, C, C.toBC, [])` at `C`: its killed typing is Refl at `C`'s own LLBCα index, `C` is
    forgettable inside (descended from the stop's forgettability), and the written stop re-checks by
    RightForget at `α_t` (`BC.SubtypeTF.rfHeadReplace_m519A`); `α_t` is live (a dead one would make the
    lockstep peel the layer). No index retarget is needed (AC-5's blocking member is irrelevant) and no
    descent of the killed derivation (AC-3's `replaceV`). -/
theorem Env.arbRF_m519A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {pos : Nat} {x : String} {root : Value} {P₁ : PathElems} {a : Option Lifetime}
    {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hb : Ω.bindings[pos]? = some (.named x, root)) (hcur : pos < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong P₁) (hl : Ω.lookup pos = some root)
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁))
    {Q₁ Rm : PathElems} {Α' : BC.LftSet} {v₁ : Value} {τ₁ : BC.Ty} {Pm : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {v_c : Value} {vis : Bool}
    {β₀ : Lifetime} {βr : Option Lifetime} {τ_fr : BC.Ty} {τs : List BC.Ty}
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c
      (.mutBorrow β τ_f τ_p₁) Q₁ Α' τ₁)
    (hr₁ : Read c Q₁ v₁) (hwv : v₁.toBC.WellFormed D Δ.toBC)
    (hnp : BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hrC : Read v₁ Rm (.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs))
    (hsm : v₁.SLPathFP Rm Pm)
    (hpre : ∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y → ¬ y.IsMB_m434B ∧ ¬ y.IsRLt_m434B)
    (hspine : c.LoanSpineAlong false (Q₁ ++ Rm))
    (hopen : ∃ (R' : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ_p_0' τ_p' : BC.Ty) (v : Value),
      Read (.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs) R' (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' v) ∧
        PathElem.bot ∉ R' ∧ (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs).NoVmlAlong R')
    (hxf : ∀ nd c', Write c Q₁ nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC τ₁ →
      Env.ArbContentXF_m431B D Δ Γ Ω pos P₁ c c' Q₁)
    (hRF : BC.Ty.RFHead_m519A D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update pos out) := by
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω with hΓh
  obtain ⟨αt, τ', rfl, hk, hfi⟩ := hRF
  by_cases hαt : BC.LftDead Γh αt
  · rw [BC.LftCtx.kill_eq_of_dead hαt] at hk
    exact absurd hk (hnp.1 αt τ' rfl)
  obtain ⟨t, rfl⟩ : ∃ t, αt = some t := by
    cases αt with
    | none => exact absurd (.emptyDead rfl) hαt
    | some t => exact ⟨t, rfl⟩
  have ht : BC.LftLive Γh t := Classical.byContradiction fun hn => hαt (.dead rfl hn)
  /- the reservation `C`: its view well formed, valid, forgettable inside -/
  have hrCc : Read c (Q₁ ++ Rm) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs) := hr₁.append hrC
  have hwfC := Value.WellFormed.read_at_spine hrCc hcwf (Value.LoanSpineAlong.foldedSpine _ hspine)
  have hwCT : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs).toBC.WellFormed D Δ.toBC :=
    (hwfC.weak hD).toBCWF
  have hrAll : Read root (P₁ ++ .loan :: (Q₁ ++ Rm))
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs) :=
    hrK.append (Read.cons_iff.mpr ⟨c, rfl, hrCc⟩)
  have halC : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨pos, []⟩) hl (.base rfl rfl))).read hrAll
  have hvC : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs).toBC.ValidLifetimes Γh :=
    toBC_allLive (hwfC.weak hD) halC rfl
  have hLC := hsm.read_toBC hrC
  obtain ⟨Α'', ins'', hfC⟩ := hLC.forgettable_m362B hD hwv hfi
  have hfCi : BC.Forgettable D Δ.toBC Γh Α'' true
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs).toBC := by
    cases ins'' with
    | false => exact hfC.inside_true
    | true => exact hfC
  /- the written stop re-checks by RightForget at `α_t` -/
  set u := (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs).toBC with hu
  have hto : (Value.virtualMutLoan t t (.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs) u
      []).toBC = .mutLoan (some t) u := by
    simp [Value.toBC, latestFuture]
  have hwL : (BC.Ty.mutLoan (some t) u).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwCT, by simp⟩
  have hcuL : BC.Compat D u (.mutLoan (some t) u) := (BC.Compat.mutLoan (α := some t) rfl .refl).symm
  have hnm := hsm.noMB_m458B fun X S y hX hS hy => (hpre X S y hX hS hy).1
  have hstop : ∀ y', BC.Ty.LoanReplaceFP v₁.toBC Pm u (.mutLoan (some t) u) y' →
      BC.SubtypeTF D Δ.toBC Γh Α' y' (.mutLoan (some t) τ') := by
    intro y' hrep
    obtain ⟨hwy', -⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrep hwv hwL hcuL
    exact BC.SubtypeTF.rfHeadReplace_m519A hD hrep hwv hwy' hnm hk hfi
  have key : ∀ c', Write c (Q₁ ++ Rm)
      (.virtualMutLoan t t (.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs) u []) c' →
      ∃ y', Write c Q₁ y' c' ∧ BC.SubtypeTF D Δ.toBC Γh Α' y'.toBC (.mutLoan (some t) τ') := by
    intro c' hw
    obtain ⟨y, y', hry, hwy, hwv'⟩ := Write.split hw
    cases Read.det hry hr₁
    have hrep := hsm.write_toBC hrC hwy
    rw [hto] at hrep
    exact ⟨y', hwv', hstop _ hrep⟩
  have hpreM : ∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y →
      ∀ (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value),
        y ≠ .mutBorrow ℓ β₀ β' σ_0 σ u₀ := by
    intro X S y hX hS hy ℓ' β₀' β' σ_0 σ u₀ he
    exact (hpre X S y hX hS hy).1 ⟨_, _, _, _, _, _, he⟩
  exact Env.ExitWrapDRStepActC_m419I.of_vmlRes_m458B hwf hhw hb hcur hQ hrK hspine hrCc ht
    (BC.SubtypeTF.refl rfl).toSubtype ⟨Α'', hfCi⟩ hwCT hvC hopen rfl
    (fun c' hw => by
      obtain ⟨y', hwy, hy⟩ := key c' hw
      exact hcong.rebuild hwy hy)
    (fun c' hw => by
      obtain ⟨y', hwy, hy⟩ := key c' hw
      exact (hxf y' c' hwy hy).extend_m434B hr₁ hpreM)

/-- **No reservation stop survives the reservation routes** (round m531A, AC-4 of the row
    `arbCurStep_m323I`): a trans-free typing of a reserved-loan type `σ` against the stop's image
    `τ₁`, with no peel, either without the lockstep's head (the image is no reserved-loan type) or with
    a loan escape, is forget-shaped, a RightForget head, or a focused activation (X2) — every other
    head is a peel or the lockstep's congruence. So once X2 gives a step (the walk-side ACT-LIFT
    leaf), forget-shaped stops WRAP-MB / DEMOTE / WRAP-V-RES and RightForget heads the self-typed
    WRAP-V-RES, no stop at a reservation is left. -/
theorem BC.SubtypeTF.rlStop_m531A {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {α β : Option Lifetime} {τ_p τ_c τ_f τ₁ : BC.Ty}
    (hs : BC.SubtypeTF D Δ Γ Α (.resLoan α τ_p τ_c β τ_f) τ₁) (hw₁ : τ₁.WellFormed D Δ)
    (hnp : BC.Ty.NoPeel_m431B D Δ Γ Α (.resLoan α τ_p τ_c β τ_f) τ₁)
    (hst : (∀ (α' β' : Option Lifetime) (τ'_p τ'_c τ'_f : BC.Ty),
        τ₁ ≠ .resLoan α' τ'_p τ'_c β' τ'_f) ∨
      BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α (.resLoan α τ_p τ_c β τ_f) τ₁)
    (hFS : ¬ BC.SubtypeTF.ForgetShape_m434B D Δ Γ Α (.resLoan α τ_p τ_c β τ_f) τ₁)
    (hRF : ¬ BC.Ty.RFHead_m519A D Δ Γ Α (.resLoan α τ_p τ_c β τ_f) τ₁)
    (hX2 : ∀ e : BC.Ty, BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) τ_c e →
      BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) →
      BC.SubtypeTF D Δ Γ Α (.mutLoan β τ_f) τ₁ → False) : False := by
  rcases hst with hne | hle
  · generalize hσ : BC.Ty.resLoan (α : Option BC.LftVar) τ_p τ_c (β : Option BC.LftVar) τ_f = σ
      at hs hnp hFS hRF
    cases hs with
    | refl he =>
        subst he hσ
        exact hne α β τ_p τ_c τ_f rfl
    | resLoan h0 h1 _ _ _ _ _ _ =>
        subst h1
        exact hne _ _ _ _ _ rfl
    | resLoanLeft h0 _ _ hcore _ hg hcont _ =>
        rw [← hσ] at h0
        simp only [BC.Ty.resLoan.injEq] at h0
        obtain ⟨hα, rfl, rfl, hβ, rfl⟩ := h0
        obtain rfl := BC.LftVar.ofOpt_inj_m301B hα
        obtain rfl := BC.LftVar.ofOpt_inj_m301B hβ
        exact hX2 _ hcore hg hcont
    | bot h0 h1 hf hc hw =>
        subst h0 h1
        exact hFS (.bot hf hc hw)
    | mutBorrowDeadRight h1 hd hf hpq hc =>
        subst h1
        exact hFS (.mutDR hd hf hpq hc)
    | shrBorrowDeadRight h1 hd hf hc =>
        subst h1
        exact hFS (.shrDR hd hf hc)
    | mutLoanRightForget h0 h1 hsub hf =>
        subst h0 h1
        exact hRF ⟨_, _, rfl, hsub, hf⟩
    | mutLoanRight h0 h1 hsub =>
        subst h0
        exact hnp.1 _ _ h1 hsub
    | shrLoanRight h0 h1 hsub =>
        subst h0
        exact hnp.2.1 _ _ h1 hsub
    | resLoanRight h1 hdd hc1 hc2 hsub hw1 hw2 =>
        exact hnp.2.2.1 _ _ _ _ _ h1 ⟨hdd, hc1, hc2, hw1, hw2, hsub⟩
    | resBorrowRight h1 hsub hw => exact hnp.2.2.2 _ _ _ _ h1 ⟨hw, hsub⟩
    | _ => simp_all
  · rcases hle with ⟨α', σ₀, he, -, -⟩ | ⟨α', τ₀, rfl, hs' | ⟨hk, hf⟩⟩ |
      ⟨α', β', τp', τc', τf', e, he, hcore, hg, hcont⟩ | ⟨α', β', τp', τc', τf', rfl, hd, hsub⟩ |
      ⟨α', σ₀, β', τ₀, he, -⟩
    · cases he
    · exact hnp.1 α' τ₀ rfl hs'
    · exact hRF ⟨α', τ₀, rfl, hk, hf⟩
    · simp only [BC.Ty.resLoan.injEq] at he
      obtain ⟨hα, rfl, rfl, hβ, rfl⟩ := he
      obtain rfl := BC.LftVar.ofOpt_inj_m301B hα
      obtain rfl := BC.LftVar.ofOpt_inj_m301B hβ
      exact hX2 e hcore hg hcont
    · obtain ⟨hpc, hpf, hwp, hwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw₁
      exact hnp.2.2.1 _ _ _ _ _ rfl ⟨hd, hpc, .trans (.symm hpc) hpf, hwp, hwc, hsub⟩
    · cases he

/-- Proof-only (round m458B): **the reservation routes are blocked at the stop** — for the first
    node `C` at or below the stop `v₁` on the subject's path that is a mutable borrow or a reserved
    loan with a current, when `C` is such a reservation: the stop's image is not forget-shaped
    (else DEMOTE / WRAP-V-RES at `C` with the re-check by `ForgetShape.replace`), and when the stop
    is `C` itself, every focused activation (X2) of `C` heading its typing has a filtered index
    with a live member and a non-forgettable latest future (else DEMOTE, resp. WRAP-V-RES with
    `ρ = b`), and every RightForget head `C ≤ mutLoan α_t τ'` has a lockstep index member outside
    `C`'s LLBCα index that is live in `kill α_t` (else WRAP-V-RES with `ρ = α_t`, re-check Refl).
    Round m497B (P5c, AC-5): that member is also below NO member of `C`'s LLBCα index in `kill α_t`
    (else the lockstep index RETARGETS to `C`'s index in `kill α_t`, `BC.Subtype.retarget_alpha`, and
    WRAP-V-RES applies) — INDEX-UP's retarget (`Value.actDescUp_m489A`) failing in `kill α_t`.
    Round m501B (AC-5, `reports/bc3-wB-m501.md`): that member is moreover below the region `ρ` of a
    shared-loan TYPE node on a transparent path of the stored typing `τr` (in `Γ^Ω`): the lockstep's
    index retargets to the LLBCα index except where it inserts a target shared-loan region
    (`Value.LockX_m431B.ret_m501B`), and the transfer to `kill α_t` is `BC.LftLe.kill_mono` /
    `BC.LftDead.kill_mono`. Round m507A (`reports/bc3-wA-m507.md`; AC-4, crate RLS-A‴ of
    `reports/bc3-wC-m505.md`): the X2 clause gains the conjunct "no covered hides of the current
    reach (D2)": no `v'_c` with `Value.HidesCov_m453B` from `v_c` at the reservation's LLBCα index
    enlarged by the filtered index `Ι = filterLe α Α'` (covers = the inserted shared loans) and
    `v'_c.toBC ≤ e` at `∅` — else the walk-side SLR-DEMOTE (SLR-W, the fourth leaf of
    `Value.ActLeaf_m452I`, `Env.ExitWrapDRStepActC_m419I.of_slrWX2_m507A`) applies.
    Round m519A (`reports/bc3-wA-m519.md`; AC-3 and AC-5): a RightForget head of the stop
    (`BC.Ty.RFHead_m519A`), at `C` or strictly above it, gives the SELF-TYPED WRAP-V-RES at `C`
    (`Env.arbRF_m519A`: `VML(α_t, α_t, C, C.toBC, [])`, killed typing Refl at `C`'s LLBCα index, the
    written stop re-checked by RightForget) — so the RightForget-head clause (AC-5's blocking lockstep
    member, and the stored-typing parameter it needed) is GONE, and a stop strictly above `C` is
    impossible (`Rm = []`): it is forget-shaped or RightForget-headed (`Value.stopShape_m519A`), both
    giving a step (AC-3 is EMPTY). Left: the stop IS `C`, neither forget-shaped nor RightForget-headed,
    with the X2 clause (AC-4). Round m531A (`reports/bc3-wA-m531.md`; P1′ of `reports/bc3-wI-m508.md`):
    every X2 head gives the walk-side ACT-LIFT leaf (`Env.ExitWrapDRStepActC_m419I.of_actLift_m531A`:
    a VGE of the current under fresh visible shared loans, from X2's data alone), and a reservation
    stop has no head other than X2, a forget shape, a RightForget head, a peel or the lockstep's
    congruence (`BC.SubtypeTF.rlStop_m531A`): the predicate is now "the first node below the stop that
    is a mutable borrow or a live reservation is not a live reservation" (AC-4 is EMPTY); its
    parameters other than the stop and the path below it are gone. -/
def Env.ArbRLStuck_m458B (v₁ : Value) (R : PathElems) : Prop :=
  ∀ (Rm R₃ : PathElems) (C : Value), R = Rm ++ R₃ → Read v₁ Rm C →
    (∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y → ¬ y.IsMB_m434B ∧ ¬ y.IsRLt_m434B) →
    C.IsRLt_m434B → False

/-- **The reservation routes at a stop of the lockstep** (round m458B; R3–R4 of
    `reports/bc3-wI-m452.md`, corrected by `reports/bc3-wC-m455.md` cp. 3–4): at a stop `v₁`
    (image `τ₁`, no peel) whose first node `C` on the subject's path that is a mutable borrow or a
    reserved loan with a current is such a reservation, an AWc step writes a reservation leaf at
    `C`:
    * a forget-shaped stop (at or above `C`): `C`'s view is forgettable (descended from the stop's),
      DEMOTE when its activation lifetime is dead, else WRAP-V-RES with `ρ = b`
      (`of_resForg_m458B`); the written stop re-checks by `ForgetShape.replace` (the leaf's view
      `mutLoan β τ_f*` is forgettable wherever `C`'s is, `BC.Forgettable.replaceG_m458B`);
    * a focused activation of `C = v₁` (X2): DEMOTE when the filtered index is dead
      (`of_resX2Dead_m458B`, crate RLA), else WRAP-V-RES `ρ = b` when the future is forgettable
      inside (crate RLS-A′), else (round m507A) the walk-side SLR-DEMOTE when covered hides of the
      current reach (D2) (`of_slrW_m507A`, one fresh visible shared loan per member of the filtered
      index; crate RLS-A‴); the re-check is the activation's continuation (under the wraps by
      Subtype-SharedLoan-Subsumed, `shrWrapTy_subtypeTF_m117C`);
    * a RightForget head `C = v₁ ≤ mutLoan α_t τ'`: WRAP-V-RES with `ρ = α_t`, `τ_N = τ'` (crate
      RLS-A″; `α_t` is live, else the lockstep would peel `mutLoan α_t`), the self-typing the
      RightForget premise at `C`'s LLBCα index when the lockstep index's other members are dead
      in `kill α_t`; the re-check is Refl. Round m519A: replaced by the SELF-TYPED leaf
      `VML(α_t, α_t, C, C.toBC, [])` at any RightForget head of the stop, at `C` or above it
      (`Env.arbRF_m519A`), the re-check by RightForget; a stop strictly above `C` is forget-shaped or
      RightForget-headed (`Value.stopShape_m519A`; new premises `hs₁`, `hst`, `hnj`).
    Round m531A: at a stop AT `C`, every focused activation gives the walk-side ACT-LIFT leaf
    (`of_actLift_m531A`, replacing round m507A's hides producer) and no other head is left
    (`BC.SubtypeTF.rlStop_m531A`): the routes are never blocked at a first reservation.
    Otherwise the routes are blocked (`Env.ArbRLStuck_m458B`). -/
theorem Env.arbRes_m458B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {pos : Nat} {x : String} {root : Value} {P₁ P₂ : PathElems} {a : Option Lifetime}
    {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {M : Value}
    (hb : Ω.bindings[pos]? = some (.named x, root)) (hcur : pos < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong P₁) (hl : Ω.lookup pos = some root)
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hwT : (BC.Ty.mutBorrow β τ_f τ_p₁).WellFormed D Δ.toBC)
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁))
    (hvis : c.VisibleAlong P₂) (hrM : Read c P₂ M) (hMmb : M.IsMB_m434B)
    {Q₁ : PathElems} {e : PathElem} {Q₂ : PathElems} {Α' : BC.LftSet} {v₁ : Value} {τ₁ : BC.Ty}
    (hRe : P₂ = Q₁ ++ e :: Q₂)
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c
      (.mutBorrow β τ_f τ_p₁) Q₁ Α' τ₁)
    (hr₁ : Read c Q₁ v₁) (hs₁ : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hnp : BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hst : ¬ Value.DrHead_m301B v₁ e τ₁ ∨
      BC.SubtypeTF.LoanEscape_m301B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hnj : ¬ ∃ (y₀ : Value) (u₂ : BC.Ty), v₁.childAt e = some y₀ ∧
      Value.JointR_m434B D Δ.toBC (Env.hctx Γ Ω) Α' v₁ τ₁ e u₂ ∧
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' y₀.toBC u₂)
    (hxf : ∀ nd c', Write c Q₁ nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC τ₁ →
      Env.ArbContentXF_m431B D Δ Γ Ω pos P₁ c c' Q₁) :
    (∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') ∨
      Env.ArbRLStuck_m458B v₁ (e :: Q₂) := by
  classical
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω with hΓh
  subst hRe
  obtain ⟨hvQ₁, hvis₁⟩ := (Read.visibleAlong_append hr₁ (e :: Q₂)).mp hvis
  have hwv : v₁.toBC.WellFormed D Δ.toBC := by
    have hyw := Value.WellFormed.read_at_spine hr₁ hcwf
      (Value.LoanSpineAlong.foldedSpine Q₁ (Value.VisibleAlong.loanSpine Q₁ hvQ₁))
    exact (hyw.weak hD).toBCWF
  have halK : (Value.activatedResBorrow a τ_p₁ β τ_f c).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨pos, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨-, hβv, -, hpv, hfv⟩ := halK
  have hvT : (BC.Ty.mutBorrow β τ_f τ_p₁).ValidLifetimes Γh :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hfv, hpv⟩
  have hwτ₁ : τ₁.WellFormed D Δ.toBC := hcong.wellFormed hD hwT
  have hvτ₁ : τ₁.ValidLifetimes Γh := hcong.allValid hvT
  by_cases hAW : ∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω'
  · exact .inl hAW
  have hAWx : (∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update pos out)) → False :=
    fun ⟨_, h⟩ => hAW ⟨_, h⟩
  refine .inr fun Rm R₃ C hR hrC hpre hC => ?_
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, βr, τ_fr, τs, rfl⟩ := hC
  have hvRm := (Read.visibleAlong_append hrC R₃).mp (hR ▸ hvis₁)
  obtain ⟨Pm, hsm⟩ := Value.VisibleAlong.slPathFP_m458B Rm hvRm.1 hpre
  have hrCc : Read c (Q₁ ++ Rm) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs) :=
    hr₁.append hrC
  have hspine : c.LoanSpineAlong false (Q₁ ++ Rm) := by
    have h2 := (Read.visibleAlong_append hrCc R₃).mp (by rw [List.append_assoc, ← hR]; exact hvis)
    exact Value.VisibleAlong.loanSpine _ h2.1
  /- the subject in the reservation's current -/
  obtain ⟨ℓM, αM₀, αM, τM0, τM, wM, rfl⟩ := hMmb
  have hrM' : Read c ((Q₁ ++ Rm) ++ R₃) (.mutBorrow ℓM αM₀ αM τM0 τM wM) := by
    rw [List.append_assoc, ← hR]
    exact hrM
  obtain ⟨m, hm, hrMC⟩ := hrM'.split
  cases Read.det hm hrCc
  obtain ⟨R₃', hR₃, hrMv, hvc⟩ : ∃ R₃', R₃ = .loan :: R₃' ∧
      Read v_c R₃' (.mutBorrow ℓM αM₀ αM τM0 τM wM) ∧ v_c.VisibleAlong R₃' := by
    cases R₃ with
    | nil => cases Read.det hrMC (.base rfl rfl)
    | cons e' R₃' =>
        obtain ⟨y, hy, hyv⟩ := Value.visibleAlong_cons.mp hvRm.2
        cases e' with
        | loan =>
            simp only [Value.visibleChildAt, Option.some.injEq] at hy
            subst hy
            obtain ⟨y', hy', hr'⟩ := Read.cons_iff.mp hrMC
            simp only [Value.childAt, Option.some.injEq] at hy'
            subst hy'
            exact ⟨R₃', rfl, hr', hyv⟩
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.visibleChildAt] at hy
  obtain ⟨hbR₃, hvR₃⟩ := (Value.VisibleAlong.loanSpine R₃' hvc).botVml
  have hopen : ∃ (R' : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ_p_0' τ_p' : BC.Ty) (v : Value),
      Read v_c R' (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' v) ∧ PathElem.bot ∉ R' ∧
        v_c.NoVmlAlong R' :=
    ⟨R₃', ℓM, αM₀, αM, τM0, τM, wM, hrMv, hbR₃, hvR₃⟩
  /- the BC view of the reservation and of its leaves -/
  have hLC := hsm.read_toBC hrC
  have hwC := hLC.wellFormed hwv
  have hwCT : (BC.Ty.resLoan α τ_p v_c.toBC βr (latestFuture τ_fr τs)).WellFormed D Δ.toBC := by
    simpa only [Value.toBC] using hwC
  obtain ⟨hpc, hpf, -, -, hwτf, -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwCT
  have hcompC : BC.Compat D (BC.Ty.resLoan α τ_p v_c.toBC βr (latestFuture τ_fr τs))
      (.mutLoan βr (latestFuture τ_fr τs)) :=
    BC.Compat.resLoan_mutLoan_m458B hpc (.trans (.symm hpc) hpf)
  have hwN : (BC.Ty.mutLoan βr (latestFuture τ_fr τs)).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwτf, hβc⟩
  have hpreM : ∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y →
      ∀ (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value),
        y ≠ .mutBorrow ℓ β₀ β' σ_0 σ u₀ := by
    intro X S y hX hS hy ℓ' β₀' β' σ_0 σ u₀ he
    exact (hpre X S y hX hS hy).1 ⟨_, _, _, _, _, _, he⟩
  have key : ∀ d c', d.toBC = .mutLoan βr (latestFuture τ_fr τs) → Write c (Q₁ ++ Rm) d c' →
      ∃ y', Write c Q₁ y' c' ∧
        BC.Ty.LoanReplaceFP v₁.toBC Pm (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs).toBC
          (.mutLoan βr (latestFuture τ_fr τs)) y'.toBC := by
    intro d c' hd hw
    obtain ⟨y, y', hry, hwy, hwv'⟩ := Write.split hw
    cases Read.det hry hr₁
    have hrep := hsm.write_toBC hrC hwy
    rw [hd] at hrep
    exact ⟨y', hwv', hrep⟩
  have hFSn : ¬ BC.SubtypeTF.ForgetShape_m434B D Δ.toBC Γh Α' v₁.toBC τ₁ := by
    intro hFS
    refine hAWx ?_
    /- a forget-shaped stop: the reservation's view is forgettable; the written stop re-checks -/
    obtain ⟨Α0, ins0, hf0⟩ := hFS.forg
    obtain ⟨Α'', ins'', hfC⟩ := hLC.forgettable_m362B hD hwv hf0
    have hJ : ∀ y', BC.Ty.LoanReplaceFP v₁.toBC Pm
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs).toBC
        (.mutLoan βr (latestFuture τ_fr τs)) y' → BC.SubtypeTF D Δ.toBC Γh Α' y' τ₁ := by
      intro y' hrep
      obtain ⟨-, hcy⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrep hwv hwN
        (by simpa only [Value.toBC] using hcompC)
      exact hFS.replace y' (fun Γ' Α ins hf => BC.Forgettable.replaceG_m458B hD
        (fun Α₁ ins₁ hfu => BC.Forgettable.resLoanHalf_m458B hD hwCT
          (by simpa only [Value.toBC] using hfu)) hrep hwv
        (hsm.noMB_m458B fun X S y hX hS hy => (hpre X S y hX hS hy).1) hf) hcy
    exact Env.ExitWrapDRStepActC_m419I.of_resForg_m458B hwf hhw hb hcur hQ hrK hspine hrCc
      ⟨Α'', ins'', by simpa only [Value.toBC] using hfC⟩ hopen
      (fun d c' hd hw => by
        obtain ⟨y', hwy, hrep⟩ := key d c' hd hw
        exact hcong.rebuild hwy (hJ _ hrep))
      (fun d c' hd hw => by
        obtain ⟨y', hwy, hrep⟩ := key d c' hd hw
        exact (hxf y' c' hwy (hJ _ hrep)).extend_m434B hr₁ hpreM)
  /- round m519A (AC-3 / AC-5): a RightForget head of the stop, at `C` or above it, is the
     self-typed WRAP-V-RES at `C` -/
  have hRFn : ¬ BC.Ty.RFHead_m519A D Δ.toBC Γh Α' v₁.toBC τ₁ := fun hRF =>
    hAWx (Env.arbRF_m519A hwf hhw hb hcur hQ hl hrK hcwf hcong hr₁ hwv hnp hrC hsm hpre hspine
      ⟨.loan :: R₃', ℓM, αM₀, αM, τM0, τM, wM, Read.cons_iff.mpr ⟨v_c, rfl, hrMv⟩,
        by simpa using hbR₃,
        Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by cases he) rfl hvR₃⟩ hxf hRF)
  /- round m519A (AC-3): a stop strictly above `C` is not a reservation, hence forget-shaped or
     RightForget-headed (`Value.stopShape_m519A`): both gave a step -/
  have hRm0 : Rm = [] := by
    by_contra hne
    obtain ⟨e', Rm', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hrl : ¬ v₁.IsRLt_m434B := fun h =>
      (hpre [] (e' :: Rm') v₁ rfl (List.cons_ne_nil _ _) (.base rfl rfl)).2 h
    obtain ⟨y₀, hch0, -⟩ := Value.visibleAlong_cons.mp hvis₁
    rcases Value.stopShape_m519A hch0 hs₁ hnp hst hnj hrl with h | h
    · exact hFSn h
    · exact hRFn h
  /- the stop is the reservation -/
  subst hRm0
  cases Read.det hrC (.base rfl rfl)
  simp only [List.append_nil] at hspine hrCc
  /- round m531A (AC-4, P1′ of `reports/bc3-wI-m508.md`): every focused activation heading the
     stop's typing gives the walk-side ACT-LIFT leaf (a VGE of the current under fresh visible
     shared loans, from X2's data alone, `of_actLift_m531A`) -/
  have hX2 : ∀ e₂ : BC.Ty, BC.Subtype D Δ.toBC Γh (BC.LftSet.filterLe Γh α Α') v_c.toBC e₂ →
      BC.Forgettable D Δ.toBC Γh ∅ false (.mutBorrow none τ_p e₂) →
      BC.SubtypeTF D Δ.toBC Γh Α' (.mutLoan βr (latestFuture τ_fr τs)) τ₁ → False :=
    fun e₂ hcore hg hcont => hAWx (Env.ExitWrapDRStepActC_m419I.of_actLift_m531A hwf hhw hb
      hcur hQ hrK hspine hr₁ hcore hg hcont hopen
      (fun nd c' hw hs => hcong.rebuild hw hs) (fun nd c' hw hs => hxf nd c' hw hs))
  /- round m531A: a reservation stop has no other head (`BC.SubtypeTF.rlStop_m531A`) -/
  have hst' : (∀ (α' β' : Option Lifetime) (τ'_p τ'_c τ'_f : BC.Ty),
        τ₁ ≠ .resLoan α' τ'_p τ'_c β' τ'_f) ∨
      BC.SubtypeTF.LoanEscape_m301B D Δ.toBC Γh Α'
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ βr τ_fr τs).toBC τ₁ := by
    rcases hst with hnd | hle
    · obtain ⟨y₀, hch0, -⟩ := Value.visibleAlong_cons.mp hvis₁
      cases e with
      | loan => exact .inl fun α' β' τ'_p τ'_c τ'_f he => hnd (by subst he; trivial)
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.visibleChildAt] at hch0
    · exact .inr hle
  exact BC.SubtypeTF.rlStop_m531A (by simpa only [Value.toBC] using hs₁) hwτ₁
    (by simpa only [Value.toBC] using hnp) (by simpa only [Value.toBC] using hst')
    (by simpa only [Value.toBC] using hFSn) (by simpa only [Value.toBC] using hRFn) hX2

/-- **STOP-DR: the dead wrap below a RightForget head re-checks through the body** (round m531A,
    AC-6 of the row `arbCurStep_m323I`, `reports/bc3-wI-m524.md` cp. 2, crate NF1): for a stop `σ`
    typed by Subtype-MutableLoan-RightForget at `α_t` (`σ` forgettable inside), replacing a mutable
    borrow `C` read along a loan path crossing no mutable borrow by the wrap image
    `W = &∅ mut (⊥τ_p | ⊥τ_p)` keeps the RightForget typing as soon as the replaced stop is below the
    premise's target in the BODY's context `kill α_t` (a Dead-Right / `⊥` image of `C` there, as at
    NF1, where the stop's own context relates `C` to a live node): `W` is forgettable everywhere, so
    the replaced stop stays forgettable inside (`BC.Forgettable.replaceGI_m519A`). -/
theorem BC.SubtypeTF.stopDR_m531A {Δ : BC.TyVarCtx} (hD : D.WellFormed) {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ σ' : BC.Ty} {R : BC.PathElems} {a : Option Lifetime} {τp x : BC.Ty}
    {αt : Option Lifetime} {τ' : BC.Ty}
    (hrep : BC.Ty.LoanReplaceFP σ R (.mutBorrow a τp x)
      (.mutBorrow (none : Option Lifetime) (.bot τp) (.bot τp)) σ')
    (hwσ : σ.WellFormed D Δ)
    (hnm : ∀ (R₁ R₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
      R = R₁ ++ .deref :: R₂ → ¬ BC.Ty.LoanAtFP σ R₁ (.mutBorrow b p c))
    (hf : BC.Forgettable D Δ Γ Α true σ) (hk : BC.SubtypeTF D Δ (Γ.killOpt αt) Α σ' τ') :
    BC.SubtypeTF D Δ Γ Α σ' (.mutLoan αt τ') :=
  .mutLoanRightForget rfl rfl hk (BC.Forgettable.replaceGI_m519A hD
    (fun Α₀ ins _ _ => BC.Forgettable.wImg_m434B _ Γ Α₀ ins) hrep hwσ hnm rfl hf)

/-- Proof-only (round m531A): **no dead wrap below the stop re-checks** — for every mutable borrow
    `C` on the subject's path at or below the stop `v₁` (at `Rm`, a prefix of the path below the
    stop; it may lie inside a reservation's current, a shared loan, a constructor, …) such that no
    hidden-unprotected mutable borrow is crossed strictly between `v₁` and `C` (so no crossing fact is
    owed below the stop), when `C` is BC-forgettable (at some index), the stop written with the wrap
    `DMB(∅, ⊥τ_p, ⊥τ_p, ⊥τ_p, ⊥τ_p, some C)` (image `W = &∅ mut (⊥τ_p | ⊥τ_p)`) at `C` is NOT below
    the stop's image `τ₁` (else the AWc step `Env.ExitWrapDRStepActC_m419I.of_wrapW_m434B` exists).
    This is the semantic form of every dead-wrap route at a stop: WRAP-MB (`ForgetShape.replace`),
    the anchored replacement (`BC.SubtypeTF.replaceWF_m434B`, under `PromOK`) and STOP-DR
    (`BC.SubtypeTF.stopDR_m531A`: under a RightForget head it suffices that the written stop is below
    the premise's target in the body's context; `Env.ArbWStuck_m531A.stopDR`). -/
def Env.ArbWStuck_m531A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (Α' : BC.LftSet) (v₁ : Value) (τ₁ : BC.Ty) (R : PathElems) : Prop :=
  ∀ (Rm R₃ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value), R = Rm ++ R₃ →
    Read v₁ Rm (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y →
      ∀ (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value),
        y = .mutBorrow ℓ' β₀ β' σ_0 σ u₀ → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω → False) →
    (∃ (Α'' : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins (.mutBorrow α τ_p w.toBC)) →
    (∀ v₁', Write v₁ Rm (.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
        (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) v₁' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' v₁'.toBC τ₁) → False

/-- **STOP-DR read off the residue** (round m531A): at a stuck stop whose image is a RightForget head
    `τ₁ = mut_loan(α_t, τ')` (`v₁` forgettable inside), the wrap at the first mutable borrow `C` below
    it (along an `SLPathFP` segment, no mutable borrow crossed strictly between) is not below `τ'` in
    the body's context `kill α_t` either: for some written stop the body re-check fails. -/
theorem Env.ArbWStuck_m531A.stopDR {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {Α' : BC.LftSet}
    {v₁ : Value} {τ₁ : BC.Ty} {R : PathElems} (hD : D.WellFormed)
    (h : Env.ArbWStuck_m531A D Δ Γ Ω Α' v₁ τ₁ R) (hwv : v₁.toBC.WellFormed D Δ.toBC)
    {αt : Option Lifetime} {τ' : BC.Ty} (hτ₁ : τ₁ = .mutLoan αt τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true v₁.toBC)
    {Rm R₃ : PathElems} {Pm : BC.PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hR : R = Rm ++ R₃)
    (hrC : Read v₁ Rm (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hsm : v₁.SLPathFP Rm Pm)
    (hpre : ∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y → ¬ y.IsMB_m434B) :
    ¬ ∀ y' : BC.Ty, BC.Ty.LoanReplaceFP v₁.toBC Pm (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC
        (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) y' →
      BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt αt) Α' y' τ' := by
  intro hk
  subst hτ₁
  have hnm := hsm.noMB_m458B hpre
  obtain ⟨Α'', ins'', hfC⟩ := (hsm.read_toBC hrC).forgettable_m362B hD hwv hf
  refine h Rm R₃ ℓ α₀ α τ_p_0 τ_p w hR hrC
    (fun X S y hX hS hy ℓ' β₀ β' σ_0 σ u₀ he _ _ => hpre X S y hX hS hy ⟨_, _, _, _, _, _, he⟩)
    ⟨Α'', ins'', by simpa only [Value.toBC] using hfC⟩ fun v₁' hw => ?_
  have hrep := hsm.write_toBC hrC hw
  have hbto : (Value.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC =
      .mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p) := by
    simp only [Value.toBC]
  rw [hbto] at hrep
  have hrep' : BC.Ty.LoanReplaceFP v₁.toBC Pm (.mutBorrow α τ_p w.toBC)
      (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) v₁'.toBC := by
    simpa only [Value.toBC] using hrep
  exact BC.SubtypeTF.stopDR_m531A hD hrep' hwv hnm hf (hk _ hrep)

/-- **The dead wrap below a stop, semantically** (round m531A): either an AWc step, or
    `Env.ArbWStuck_m531A`. -/
theorem Env.arbW_m531A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {pos : Nat} {x : String} {root : Value} {P₁ : PathElems} {a : Option Lifetime}
    {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hb : Ω.bindings[pos]? = some (.named x, root)) (hcur : pos < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong P₁)
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    {Q₁ R : PathElems} {Α' : BC.LftSet} {v₁ : Value} {τ₁ : BC.Ty}
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c
      (.mutBorrow β τ_f τ_p₁) Q₁ Α' τ₁)
    (hr₁ : Read c Q₁ v₁) (hspine : ∀ {Rm R₃ : PathElems} {C : Value}, R = Rm ++ R₃ →
      Read v₁ Rm C → c.LoanSpineAlong false (Q₁ ++ Rm))
    (hxf : ∀ nd c', Write c Q₁ nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC τ₁ →
      Env.ArbContentXF_m431B D Δ Γ Ω pos P₁ c c' Q₁) :
    (∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') ∨ Env.ArbWStuck_m531A D Δ Γ Ω Α' v₁ τ₁ R := by
  by_cases hAW : ∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω'
  · exact .inl hAW
  refine .inr fun Rm R₃ ℓ α₀ α τ_p_0 τ_p w hR hrC hnm hfv hJ => hAW ?_
  have key : ∀ c', Write c (Q₁ ++ Rm)
      (.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
        (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
      ∃ y', Write c Q₁ y' c' ∧ BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' y'.toBC τ₁ := by
    intro c' hw
    obtain ⟨y, y', hry, hwy, hwv'⟩ := Write.split hw
    cases Read.det hry hr₁
    exact ⟨y', hwv', hJ y' hwy⟩
  obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_wrapW_m434B hwf hhw hb hcur hQ hrK
    (hspine hR hrC) (hr₁.append hrC) hfv
    (fun c' hw => by
      obtain ⟨y', hwy, hs⟩ := key c' hw
      exact hcong.rebuild hwy hs)
    (fun c' hw => by
      obtain ⟨y', hwy, hs⟩ := key c' hw
      exact (hxf y' c' hwy hs).extendNA_m434B hr₁ hnm)
  exact ⟨_, h⟩

/-- Proof-only (round m531A): **no self-typed WRAP-V-RES below the stop re-checks** — for every live
    reservation `C` on the subject's path at or below the stop `v₁` (at `Rm`, any loan-spine prefix)
    with no hidden-unprotected mutable borrow crossed strictly between, when `C` is BC-forgettable
    inside, for every live `ρ` the stop written with `VML(ρ, ρ, C, C.toBC, [])` at `C` (killed typing
    Refl) is NOT below the stop's image `τ₁` (else the AWc step
    `Env.ExitWrapDRStepActC_m419I.of_vmlRes_m458B` exists). The semantic form of round m519A's
    self-typed WRAP-V-RES (`Env.arbRF_m519A`), for a reservation below crossed borrows. -/
def Env.ArbVStuck_m531A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (Α' : BC.LftSet) (v₁ : Value) (τ₁ : BC.Ty) (R : PathElems) : Prop :=
  ∀ (Rm R₃ : PathElems) (C : Value), R = Rm ++ R₃ → Read v₁ Rm C → C.IsLiveRes →
    (∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y →
      ∀ (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value),
        y = .mutBorrow ℓ' β₀ β' σ_0 σ u₀ → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω → False) →
    (∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' true C.toBC) →
    ∀ ρ : Lifetime, BC.LftLive (Env.hctx Γ Ω) ρ →
    (∀ v₁', Write v₁ Rm (.virtualMutLoan ρ ρ C C.toBC []) v₁' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' v₁'.toBC τ₁) → False

/-- **The self-typed WRAP-V-RES below a stop, semantically** (round m531A): either an AWc step, or
    `Env.ArbVStuck_m531A`. The open borrow the reservation holds is the subject below it. -/
theorem Env.arbV_m531A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {pos : Nat} {x : String} {root : Value} {P₁ : PathElems} {a : Option Lifetime}
    {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hb : Ω.bindings[pos]? = some (.named x, root)) (hcur : pos < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong P₁) (hl : Ω.lookup pos = some root)
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁))
    {Q₁ R : PathElems} {Α' : BC.LftSet} {v₁ : Value} {τ₁ : BC.Ty}
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c
      (.mutBorrow β τ_f τ_p₁) Q₁ Α' τ₁)
    (hr₁ : Read c Q₁ v₁) (hspine : ∀ {Rm R₃ : PathElems} {C : Value}, R = Rm ++ R₃ →
      Read v₁ Rm C → c.LoanSpineAlong false (Q₁ ++ Rm))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrM : Read v₁ R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hvR : v₁.VisibleAlong R)
    (hxf : ∀ nd c', Write c Q₁ nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC τ₁ →
      Env.ArbContentXF_m431B D Δ Γ Ω pos P₁ c c' Q₁) :
    (∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') ∨ Env.ArbVStuck_m531A D Δ Γ Ω Α' v₁ τ₁ R := by
  by_cases hAW : ∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω'
  · exact .inl hAW
  refine .inr fun Rm R₃ C hR hrC hlr hnm hfb ρ hρ hJ => hAW ?_
  have hD : D.WellFormed := hwf.declsWf
  subst hR
  have hrCc : Read c (Q₁ ++ Rm) C := hr₁.append hrC
  have hsp := hspine rfl hrC
  have hwfC := Value.WellFormed.read_at_spine hrCc hcwf (Value.LoanSpineAlong.foldedSpine _ hsp)
  have hwCT : C.toBC.WellFormed D Δ.toBC := (hwfC.weak hD).toBCWF
  have hrAll : Read root (P₁ ++ .loan :: (Q₁ ++ Rm)) C := hrK.append (Read.cons_iff.mpr ⟨c, rfl, hrCc⟩)
  have halC : C.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨pos, []⟩) hl (.base rfl rfl))).read hrAll
  have hvC : C.toBC.ValidLifetimes (Env.hctx Γ Ω) := toBC_allLive (hwfC.weak hD) halC rfl
  obtain ⟨m, hm, hmM⟩ := hrM.split
  cases Read.det hm hrC
  have hvR₃ : C.VisibleAlong R₃ := ((Read.visibleAlong_append hrC R₃).mp hvR).2
  obtain ⟨hbR₃, hnvR₃⟩ := (Value.VisibleAlong.loanSpine R₃ hvR₃).botVml
  have hnb : C.childAt .bot = none := by
    cases C with
    | resLoan res => cases res with
      | true => rfl
      | false => exact absurd hlr (by simp [Value.IsLiveRes])
    | _ => exact absurd hlr (by simp [Value.IsLiveRes])
  have key : ∀ c', Write c (Q₁ ++ Rm) (.virtualMutLoan ρ ρ C C.toBC []) c' →
      ∃ y', Write c Q₁ y' c' ∧ BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' y'.toBC τ₁ := by
    intro c' hw
    obtain ⟨y, y', hry, hwy, hwv'⟩ := Write.split hw
    cases Read.det hry hr₁
    exact ⟨y', hwv', hJ y' hwy⟩
  obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_vmlRes_m458B hwf hhw hb hcur hQ hrK hsp hrCc
    hρ (BC.SubtypeTF.refl rfl).toSubtype hfb hwCT hvC
    ⟨R₃, ℓ, α₀, α, τ_p_0, τ_p, w, hmM, hbR₃, hnvR₃⟩ hnb
    (fun c' hw => by
      obtain ⟨y', hwy, hy⟩ := key c' hw
      exact hcong.rebuild hwy hy)
    (fun c' hw => by
      obtain ⟨y', hwy, hy⟩ := key c' hw
      exact (hxf y' c' hwy hy).extendNA_m434B hr₁ hnm)
  exact ⟨_, h⟩

/-- Proof-only (round m434B): **a stop of the lockstep strictly above the subject where no AWc route
    applies** (`Ht`: the routes that need the stored typing hidden-free are available): the
    extended lockstep (loan-Right peels and joints) of the stored typing `&β mut (τ_f | τ_p₁)` stops
    at a node `v₁` (image `τ₁` maximally peeled, without the lockstep's head or a loan escape, no
    joint `Value.JointR_m434B` continuing it, not a mutable borrow with a `⊥` / Dead-Right image),
    and
    - WRAP-MB is blocked: the first node at or below `v₁` on the subject's path that is a mutable
      borrow or a reserved loan with a current is such a reserved loan, or the image is not
      forget-shaped; and
    - when `Ht`, the replacement route is blocked too: the first node at or below `v₁` that is a
      mutable borrow with an ANCHORED view or a reserved loan with a current (the subject at the
      latest) is such a reserved loan (RL), or a mutable borrow such that a promise of a borrow
      crossed before it names a hidden lifetime (NF). (`v₁` is then forgettable:
      `Value.stopForg_m434B`.)
    Round m531A: the reservation routes leave no first reservation (`Env.ArbRLStuck_m458B`), so the
    (RL) alternatives hold only of a reservation strictly below the first (non-anchored) mutable
    borrow; and no dead wrap at a mutable borrow below the stop (with no hidden-unprotected borrow
    crossed between) re-checks the stop's image (`Env.ArbWStuck_m531A`; STOP-DR). -/
def Env.ArbStopStuck_m434B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (Ht : Prop)
    (root : Value) (P₁ : PathElems) (c : Value) (β : Option Lifetime) (τ_f τ_p₁ : BC.Ty)
    (P₂ : PathElems) : Prop :=
  ∃ (Q₁ : PathElems) (e : PathElem) (Q₂ : PathElems) (Α' : BC.LftSet) (v₁ : Value) (τ₁ : BC.Ty),
    P₂ = Q₁ ++ e :: Q₂ ∧
    Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c
      (.mutBorrow β τ_f τ_p₁) Q₁ Α' τ₁ ∧ Read c Q₁ v₁ ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁ ∧
    BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁ ∧
    (¬ Value.DrHead_m301B v₁ e τ₁ ∨
      BC.SubtypeTF.LoanEscape_m301B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁) ∧
    ¬ (∃ (y₀ : Value) (u₂ : BC.Ty), v₁.childAt e = some y₀ ∧
      Value.JointR_m434B D Δ.toBC (Env.hctx Γ Ω) Α' v₁ τ₁ e u₂ ∧
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' y₀.toBC u₂) ∧
    ¬ ((∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        v₁ = .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α' v₁ τ₁) ∧
    (∃ (Rm R₃ : PathElems) (C : Value), e :: Q₂ = Rm ++ R₃ ∧ Read v₁ Rm C ∧
      (∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y → ¬ y.IsMB_m434B ∧ ¬ y.IsRLt_m434B) ∧
      (C.IsRLt_m434B ∨
        ¬ BC.SubtypeTF.ForgetShape_m434B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)) ∧
    (¬ Ht ∨
      ∃ (Rm R₃ : PathElems) (C : Value), e :: Q₂ = Rm ++ R₃ ∧ Read v₁ Rm C ∧
        (∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y →
          ¬ Env.AnchoredMB_m434B Γ Ω y ∧ ¬ y.IsRLt_m434B) ∧
        (C.IsRLt_m434B ∨
          ∃ Pm : BC.PathElems, v₁.SLPathFP Rm Pm ∧ Env.AnchoredMB_m434B Γ Ω C ∧
            ¬ BC.Ty.PromOK_m434B (fun g => g ∈ Ω.hidden) v₁.toBC Pm)) ∧
    Env.ArbRLStuck_m458B v₁ (e :: Q₂) ∧
    Env.ArbWStuck_m531A D Δ Γ Ω Α' v₁ τ₁ (e :: Q₂) ∧ Env.ArbVStuck_m531A D Δ Γ Ω Α' v₁ τ₁ (e :: Q₂)

/-- **The AWc routes at a stop of the lockstep** (round m434B): WRAP-MB below a forget-shaped stop;
    when `Ht` (the stored typing names no hidden lifetime), the replacement at the first anchored
    mutable borrow below the stop (`M` at the latest). The crossing facts above the stop are `hxf`;
    the borrows crossed below it before the wrapped one need none. -/
theorem Env.arbStop_m434B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {pos : Nat} {x : String} {root : Value} {P₁ P₂ : PathElems} {a : Option Lifetime}
    {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[pos]? = some (.named x, root)) (hcur : pos < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong P₁) (hl : Ω.lookup pos = some root)
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hwT : (BC.Ty.mutBorrow β τ_f τ_p₁).WellFormed D Δ.toBC)
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁))
    (hvis : c.VisibleAlong P₂) (hrM : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hManc : Env.AnchorV_m434B Γ Ω α)
    {Q₁ : PathElems} {e : PathElem} {Q₂ : PathElems} {Α' : BC.LftSet} {v₁ : Value} {τ₁ : BC.Ty}
    (hRe : P₂ = Q₁ ++ e :: Q₂)
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c
      (.mutBorrow β τ_f τ_p₁) Q₁ Α' τ₁)
    (hr₁ : Read c Q₁ v₁) (hs₁ : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hnp : BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hst : ¬ Value.DrHead_m301B v₁ e τ₁ ∨
      BC.SubtypeTF.LoanEscape_m301B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hnj : ¬ ∃ (y₀ : Value) (u₂ : BC.Ty), v₁.childAt e = some y₀ ∧
      Value.JointR_m434B D Δ.toBC (Env.hctx Γ Ω) Α' v₁ τ₁ e u₂ ∧
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' y₀.toBC u₂)
    (hxf : ∀ nd c', Write c Q₁ nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC τ₁ →
      Env.ArbContentXF_m431B D Δ Γ Ω pos P₁ c c' Q₁)
    (Ht : Prop) (hHt : Ht → ∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, g ∉ Ω.hidden) :
    (∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') ∨
      ((∃ (Rm R₃ : PathElems) (C : Value), e :: Q₂ = Rm ++ R₃ ∧ Read v₁ Rm C ∧
        (∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y → ¬ y.IsMB_m434B ∧ ¬ y.IsRLt_m434B) ∧
        (C.IsRLt_m434B ∨
          ¬ BC.SubtypeTF.ForgetShape_m434B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)) ∧
      (¬ Ht ∨
        ∃ (Rm R₃ : PathElems) (C : Value), e :: Q₂ = Rm ++ R₃ ∧ Read v₁ Rm C ∧
          (∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y →
            ¬ Env.AnchoredMB_m434B Γ Ω y ∧ ¬ y.IsRLt_m434B) ∧
          (C.IsRLt_m434B ∨
            ∃ Pm : BC.PathElems, v₁.SLPathFP Rm Pm ∧ Env.AnchoredMB_m434B Γ Ω C ∧
              ¬ BC.Ty.PromOK_m434B (fun g => g ∈ Ω.hidden) v₁.toBC Pm)) ∧
      Env.ArbRLStuck_m458B v₁ (e :: Q₂) ∧
      Env.ArbWStuck_m531A D Δ Γ Ω Α' v₁ τ₁ (e :: Q₂) ∧
      Env.ArbVStuck_m531A D Δ Γ Ω Α' v₁ τ₁ (e :: Q₂)) := by
  classical
  have hD : D.WellFormed := hwf.declsWf
  /- round m458B: the reservation leaves (DEMOTE, WRAP-V-RES) at the first reservation below -/
  rcases Env.arbRes_m458B hwf hhw hb hcur hQ hl hrK hwT hcwf hvis hrM ⟨_, _, _, _, _, _, rfl⟩ hRe
      hcong hr₁ hs₁ hnp hst hnj hxf with hres | hRLs
  · exact .inl hres
  subst hRe
  obtain ⟨-, hvis₁⟩ := (Read.visibleAlong_append hr₁ (e :: Q₂)).mp hvis
  obtain ⟨m₁, hm₁, hrM₁⟩ := hrM.split
  cases Read.det hm₁ hr₁
  have hwv : v₁.toBC.WellFormed D Δ.toBC := by
    have hvQ : c.VisibleAlong Q₁ := ((Read.visibleAlong_append hr₁ (e :: Q₂)).mp hvis).1
    have hyw := Value.WellFormed.read_at_spine hr₁ hcwf
      (Value.LoanSpineAlong.foldedSpine Q₁ (Value.VisibleAlong.loanSpine Q₁ hvQ))
    exact (hyw.weak hD).toBCWF
  have hspine : ∀ {Rm R₃ : PathElems} {C : Value}, e :: Q₂ = Rm ++ R₃ → Read v₁ Rm C →
      c.LoanSpineAlong false (Q₁ ++ Rm) := by
    intro Rm R₃ C hR hrC
    have hrCc : Read c (Q₁ ++ Rm) C := hr₁.append hrC
    have h2 := (Read.visibleAlong_append hrCc R₃).mp (by
      rw [List.append_assoc, ← hR]; exact hvis)
    exact Value.VisibleAlong.loanSpine _ h2.1
  /- round m531A: the dead wrap at a mutable borrow below the stop, re-checked semantically (the
     replacement route without `PromOK`; STOP-DR under a RightForget head) -/
  rcases Env.arbW_m531A hwf hhw hb hcur hQ hrK hcong hr₁ hspine hxf with h | hWs
  · exact .inl h
  rcases Env.arbV_m531A hwf hhw hb hcur hQ hl hrK hcwf hcong hr₁ hspine hrM₁ hvis₁ hxf with h | hVs
  · exact .inl h
  /- WRAP-MB at the first mutable borrow below a forget-shaped stop (m421C's ⊥-stop, crate SB) -/
  have hpart1 : (∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') ∨
      ∃ (Rm R₃ : PathElems) (C : Value), e :: Q₂ = Rm ++ R₃ ∧ Read v₁ Rm C ∧
        (∀ X S y, Rm = X ++ S → S ≠ [] → Read v₁ X y → ¬ y.IsMB_m434B ∧ ¬ y.IsRLt_m434B) ∧
        (C.IsRLt_m434B ∨
          ¬ BC.SubtypeTF.ForgetShape_m434B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁) := by
    obtain ⟨Rm, R₃, C, hR, hrC, hpre, hout⟩ :=
      Value.VisibleAlong.firstMB_m434B (e :: Q₂) hvis₁ hrM₁ ⟨_, _, _, _, _, _, rfl⟩
    rcases hout with ⟨⟨Pm, hPm⟩, ⟨ℓc, αc₀, αc, τc_0, τc, wc, rfl⟩⟩ | hrl
    · by_cases hFS : BC.SubtypeTF.ForgetShape_m434B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁
      · obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_wrapMB_m434B hwf hhw hb hcur hQ hrK
          hcong hr₁ (hspine hR hrC) hPm hrC (fun X S y hX hS hy => (hpre X S y hX hS hy).1) hwv
          hFS hxf
        exact .inl ⟨_, h⟩
      · exact .inr ⟨Rm, R₃, _, hR, hrC, hpre, .inr hFS⟩
    · exact .inr ⟨Rm, R₃, C, hR, hrC, hpre, .inl hrl⟩
  rcases hpart1 with h | hpart1
  · exact .inl h
  by_cases hHt' : Ht
  swap
  · exact .inr ⟨hpart1, .inl hHt', hRLs, hWs, hVs⟩
  have hτ := hHt hHt'
  /- the replacement route at the first anchored mutable borrow below the stop (`M` at worst) -/
  have hManc' : Env.AnchoredMB_m434B Γ Ω (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    ⟨_, _, _, _, _, _, rfl, hManc⟩
  obtain ⟨RmA, R₃A, A, hRA, hrA, hpreA, houtA⟩ :=
    Value.VisibleAlong.firstP_m434B (Env.AnchoredMB_m434B Γ Ω) (e :: Q₂) hvis₁ hrM₁ hManc'
  rcases houtA with ⟨⟨PmA, hPmA⟩, hAanc⟩ | hrlA
  · by_cases hPr : BC.Ty.PromOK_m434B (fun g => g ∈ Ω.hidden) v₁.toBC PmA
    · /- the stop is not a reserved loan with a current, hence forgettable -/
      have hrl : ¬ v₁.IsRLt_m434B := by
        rintro ⟨ℓr, α₀r, αr, τr, wr, visr, β₀r, βr, τfr, τsr, rfl⟩
        cases RmA with
        | nil =>
            cases Read.det hrA (.base rfl rfl)
            obtain ⟨_, _, _, _, _, _, he, -⟩ := hAanc
            cases he
        | cons e' R' =>
            exact (hpreA [] (e' :: R') _ rfl (List.cons_ne_nil _ _) (.base rfl rfl)).2
              ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      obtain ⟨y₀, hch0, -⟩ := Value.visibleAlong_cons.mp hvis₁
      have hfv := Value.stopForg_m434B hch0 hs₁ hnp hst hnj hrl
      obtain ⟨ℓa, αa₀, αa, τa_0, τa, wa, rfl, hancA⟩ := hAanc
      have hnm : ∀ X S y, RmA = X ++ S → S ≠ [] → Read v₁ X y →
          ∀ (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value),
            y = .mutBorrow ℓ' β₀ β' σ_0 σ u₀ → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω → False := by
        intro X S y hX hS hy ℓ' β₀ β' σ_0 σ u₀ he hh hp
        subst he
        have hE : EnvRead Ω ⟨pos, P₁ ++ .loan :: (Q₁ ++ X)⟩
            (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) :=
          .base hl (hrK.append (Read.cons_iff.mpr ⟨c, rfl, hr₁.append hy⟩))
        exact (hpreA X S _ hX hS hy).1 ⟨_, _, _, _, _, _, rfl,
          Env.AnchorV_m434B.of_viewUnprot hhw.2.1 (Env.viewUnprot_m431B hwf hhw hE hh hp)⟩
      obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_wrapReplA_m434B hwf hhw hb hcur hQ hrK
        hcong hr₁ (hspine hRA hrA) hPmA hrA hnm hwv hfv hPr hs₁ (hcong.wellFormed hD hwT)
        (fun g hg => hτ g (hcong.target_lifetimes hg)) hancA hxf
      exact .inl ⟨_, h⟩
    · exact .inr ⟨hpart1, .inr ⟨RmA, R₃A, A, hRA, hrA, hpreA, .inr ⟨PmA, hPmA, hAanc, hPr⟩⟩, hRLs,
        hWs, hVs⟩
  · exact .inr ⟨hpart1, .inr ⟨RmA, R₃A, A, hRA, hrA, hpreA, .inl hrlA⟩, hRLs, hWs, hVs⟩

/-- A node with a visible child has no `⊥` child (only `⊥` and the dead borrows have one, and they
    have no visible child; round m543A, m542C's scratch lemma without tactic broadcasting). -/
theorem Value.childAt_bot_of_visibleChildAt_m543A {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) : v.childAt .bot = none := by
  cases hb : v.childAt .bot with
  | none => rfl
  | some x =>
      cases v with
      | bot | deadMutBorrow | deadShrBorrow =>
          cases e with
          | var | deref | loan | cycle | bot | ifThenElse | field => simp [Value.visibleChildAt] at h
      | _ => simp [Value.childAt] at hb

/-- **WRAP-V-STOP** (round m543A; m542C's `wrapVStop`, `reports/bc3-wC-m542.md` cp. 3, kernel-checked
    there against this tree): at a RightForget-headed stop `v₁` of the lockstep (`τ₁ = ⌊α_t mut τ'⌋`),
    holding an open mutable borrow visibly below it, the AWc step writing the self-typed
    `VML(α_t, α_t, v₁, v₁.toBC, [])` AT the stop exists: `α_t` is live (NoPeel), the written stop
    re-checks by RightForget (`BC.SubtypeTF.rfHeadReplace_m519A` at the empty path), LLBCα
    Subtype-VirtualMutableLoan-Right (`of_vmlRes_m458B`, whose leaf no longer asks a reservation). -/
theorem Env.ExitWrapDRStepActC_m419I.of_wrapVStop_m543A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {pos : Nat} {x : String} {root : Value} {P₁ : PathElems} {a : Option Lifetime}
    {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hb : Ω.bindings[pos]? = some (.named x, root)) (hcur : pos < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong P₁) (hl : Ω.lookup pos = some root)
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁))
    {Q₁ R : PathElems} {Α' : BC.LftSet} {v₁ : Value} {τ₁ : BC.Ty}
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c
      (.mutBorrow β τ_f τ_p₁) Q₁ Α' τ₁)
    (hr₁ : Read c Q₁ v₁) (hvis : c.VisibleAlong (Q₁ ++ R))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrM : Read v₁ R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnp : BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hRF : BC.Ty.RFHead_m519A D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hxf : ∀ nd c', Write c Q₁ nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC τ₁ →
      Env.ArbContentXF_m431B D Δ Γ Ω pos P₁ c c' Q₁) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update pos out) := by
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω with hΓh
  obtain ⟨αt, τ', rfl, hk, hfi⟩ := hRF
  by_cases hαt : BC.LftDead Γh αt
  · rw [BC.LftCtx.kill_eq_of_dead hαt] at hk
    exact absurd hk (hnp.1 αt τ' rfl)
  obtain ⟨t, rfl⟩ : ∃ t, αt = some t := by
    cases αt with
    | none => exact absurd (.emptyDead rfl) hαt
    | some t => exact ⟨t, rfl⟩
  have ht : BC.LftLive Γh t := Classical.byContradiction fun hn => hαt (.dead rfl hn)
  obtain ⟨hvQ, hvR⟩ := (Read.visibleAlong_append hr₁ R).mp hvis
  have hsp : c.LoanSpineAlong false Q₁ := Value.VisibleAlong.loanSpine Q₁ hvQ
  have hwfv := Value.WellFormed.read_at_spine hr₁ hcwf (Value.LoanSpineAlong.foldedSpine _ hsp)
  have hwv : v₁.toBC.WellFormed D Δ.toBC := (hwfv.weak hD).toBCWF
  have hrAll : Read root (P₁ ++ .loan :: Q₁) v₁ := hrK.append (Read.cons_iff.mpr ⟨c, rfl, hr₁⟩)
  have halv : v₁.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨pos, []⟩) hl (.base rfl rfl))).read hrAll
  have hvv : v₁.toBC.ValidLifetimes Γh := toBC_allLive (hwfv.weak hD) halv rfl
  /- the written stop re-checks by RightForget (`rfHeadReplace_m519A` at the empty path) -/
  have hwL : (BC.Ty.mutLoan (some t) v₁.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwv, by simp⟩
  have hstop : BC.SubtypeTF D Δ.toBC Γh Α' (.mutLoan (some t) v₁.toBC) (.mutLoan (some t) τ') :=
    BC.SubtypeTF.rfHeadReplace_m519A hD .nil hwv hwL
      (fun R₁ R₂ _ _ _ hR _ => by simp at hR) hk hfi
  have hto : (Value.virtualMutLoan t t v₁ v₁.toBC []).toBC = .mutLoan (some t) v₁.toBC := by
    simp [Value.toBC, latestFuture]
  have key : ∀ c', Write c Q₁ (.virtualMutLoan t t v₁ v₁.toBC []) c' →
      BC.SubtypeTF D Δ.toBC Γh Α' (Value.virtualMutLoan t t v₁ v₁.toBC []).toBC
        (.mutLoan (some t) τ') := by
    intro c' _
    rw [hto]
    exact hstop
  /- the open borrow below the stop, visible along `R` -/
  obtain ⟨hbR, hnvR⟩ := (Value.VisibleAlong.loanSpine R hvR).botVml
  have hnb : v₁.childAt .bot = none := by
    cases R with
    | nil =>
        cases Read.det hrM (.base rfl rfl)
        rfl
    | cons e R' =>
        obtain ⟨y₀, hch, -⟩ := Value.visibleAlong_cons.mp hvR
        exact Value.childAt_bot_of_visibleChildAt_m543A hch
  exact Env.ExitWrapDRStepActC_m419I.of_vmlRes_m458B hwf hhw hb hcur hQ hrK hsp hr₁ ht
    (BC.SubtypeTF.refl rfl).toSubtype ⟨Α', hfi⟩ hwv hvv ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hrM, hbR, hnvR⟩
    hnb (fun c' hw => hcong.rebuild hw (key c' hw)) (fun c' hw => hxf _ c' hw (key c' hw))

/-- **At every stop of the lockstep an AWc step exists** (round m543A; m542C's `arbStop_m542C`):
    `Env.arbStop_m434B`'s residue (`Env.ArbStopStuck_m434B`'s shape) has a RightForget head at the
    stop (WRAP-MB blocked and no first reservation: `¬ ForgetShape`, the stop no reservation, so
    `Value.stopShape_m519A`), where WRAP-V-STOP applies (`of_wrapVStop_m543A`). So the (S) disjunct of
    `Env.ArbCurResidueS_m434B` and the stop disjunct of `Env.ArbCFStuck_m434B` are EMPTY (crates NF2,
    RL1 of `reports/bc3-wC-m542.md`, where the row was FALSE at a use). -/
theorem Env.arbStopAll_m543A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {pos : Nat} {x : String} {root : Value} {P₁ P₂ : PathElems} {a : Option Lifetime}
    {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[pos]? = some (.named x, root)) (hcur : pos < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong P₁) (hl : Ω.lookup pos = some root)
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hwT : (BC.Ty.mutBorrow β τ_f τ_p₁).WellFormed D Δ.toBC)
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁))
    (hvis : c.VisibleAlong P₂) (hrM : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hManc : Env.AnchorV_m434B Γ Ω α)
    {Q₁ : PathElems} {e : PathElem} {Q₂ : PathElems} {Α' : BC.LftSet} {v₁ : Value} {τ₁ : BC.Ty}
    (hRe : P₂ = Q₁ ++ e :: Q₂)
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c
      (.mutBorrow β τ_f τ_p₁) Q₁ Α' τ₁)
    (hr₁ : Read c Q₁ v₁) (hs₁ : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hnp : BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hst : ¬ Value.DrHead_m301B v₁ e τ₁ ∨
      BC.SubtypeTF.LoanEscape_m301B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁)
    (hnj : ¬ ∃ (y₀ : Value) (u₂ : BC.Ty), v₁.childAt e = some y₀ ∧
      Value.JointR_m434B D Δ.toBC (Env.hctx Γ Ω) Α' v₁ τ₁ e u₂ ∧
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' y₀.toBC u₂)
    (hxf : ∀ nd c', Write c Q₁ nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC τ₁ →
      Env.ArbContentXF_m431B D Δ Γ Ω pos P₁ c c' Q₁)
    (Ht : Prop) (hHt : Ht → ∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, g ∉ Ω.hidden) :
    ∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω' := by
  rcases Env.arbStop_m434B hwf hhw hb hcur hQ hl hrK hwT hcwf hvis hrM hManc hRe hcong hr₁ hs₁
      hnp hst hnj hxf Ht hHt with h | ⟨⟨Rm, R₃, C, hR, hrC, hpre, hout⟩, -, hRLs, -, -⟩
  · exact h
  have hrl : ¬ v₁.IsRLt_m434B := fun hv =>
    hRLs [] (e :: Q₂) v₁ rfl (.base rfl rfl)
      (fun X S y hX hS _ => absurd (List.append_eq_nil_iff.mp hX.symm).2 hS) hv
  have hFS : ¬ BC.SubtypeTF.ForgetShape_m434B D Δ.toBC (Env.hctx Γ Ω) Α' v₁.toBC τ₁ := by
    rcases hout with hC | hF
    · exact absurd hC (hRLs Rm R₃ C hR hrC hpre)
    · exact hF
  subst hRe
  obtain ⟨-, hvis₁⟩ := (Read.visibleAlong_append hr₁ (e :: Q₂)).mp hvis
  obtain ⟨y₀, hch, -⟩ := Value.visibleAlong_cons.mp hvis₁
  obtain ⟨m₁, hm₁, hrM₁⟩ := hrM.split
  cases Read.det hm₁ hr₁
  rcases Value.stopShape_m519A hch hs₁ hnp hst hnj hrl with hF | hRF
  · exact absurd hF hFS
  · obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_wrapVStop_m543A hwf hhw hb hcur hQ hl hrK
      hcwf hcong hr₁ hvis hrM₁ hnp hRF hxf
    exact ⟨_, h⟩

/-- Proof-only (round m434B): **the crossing-free route is stuck**: the content `c` crosses no
    hidden-unprotected mutable borrow (outside a fold hiding its chain) above the subject, so no
    crossing fact is owed, but the extended lockstep reaches the subject `n` with an image that is
    neither `⊥` nor Dead-Right and is a mutable-borrow type (DG-3 needs DEAD-GOOD) or, when not `Ht`,
    any such image; or it stops above it (`Env.ArbStopStuck_m434B`). Round m543A (AC-2a, `HtA` of
    `reports/bc3-wI-m539.md` cp. 2): the reached-subject clause is gated by `HtA` (at its use: no
    hidden lifetime of the stored typing that a fold above the ARB does NOT hide,
    `Env.HidNotAbove_m543A`), weaker than `Ht` — a hidden lifetime hidden above makes the subject
    IFHC (`Env.AnchorV_m434B.above_m543A`), so the anchored-view arguments run for it; the stop
    clause keeps `Ht`. Round m543A (S3 of `reports/bc3-wC-m542.md`): the stop clause is DELETED — at
    every stop an AWc step exists (WRAP-V-STOP, `Env.arbStopAll_m543A`). -/
def Env.ArbCFStuck_m434B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (HtA : Prop) (root : Value) (P₁ : PathElems) (c : Value) (β : Option Lifetime) (τ_f τ_p₁ : BC.Ty)
    (P₂ : PathElems) (n : Value) : Prop :=
  (∃ (Α' : BC.LftSet) (u : BC.Ty),
    Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c
      (.mutBorrow β τ_f τ_p₁) P₂ Α' u ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' n.toBC u ∧
    BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α' n.toBC u ∧
    ¬ Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α' n u ∧
    ((∃ (γ : Option Lifetime) (P C : BC.Ty), u = .mutBorrow γ P C ∧
        BC.LftDead (Env.hctx Γ Ω) γ ∧
        ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
          n = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → ¬ ∃ (Α'' : BC.LftSet) (ins : Bool),
            BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins (.mutBorrow α τ_p w.toBC)) ∨
      ¬ HtA) ∧
    (∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      n = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      (∃ (Α'' : BC.LftSet) (ins : Bool),
        BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins (.mutBorrow α τ_p w.toBC)) →
      ¬ BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
        (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) u))


/-- **The crossing-free route** (round m434B): when the content crosses no hidden-unprotected mutable
    borrow above the subject (outside a fold hiding its chain: `Env.ArbContentCF_m423B`), no
    crossing fact is owed and DEAD-GOOD is not needed: the image at `M` with a `⊥` / Dead-Right leaf,
    a Dead-Right crossing, a mutable-borrow stop with such an image, a forget-shaped stop (WRAP-MB)
    give AWc steps; when `Ht` (the stored typing names no hidden lifetime) also a RightForget /
    shared Dead-Right image at `M` and the replacement route at a stop. Used at the residue's CR /
    HDR / IDX disjuncts. -/
theorem Env.arbCF_m434B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {pos : Nat} {x : String} {root : Value} {P₁ P₂ : PathElems} {a : Option Lifetime}
    {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[pos]? = some (.named x, root)) (hcur : pos < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong P₁) (hl : Ω.lookup pos = some root)
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hwT : (BC.Ty.mutBorrow β τ_f τ_p₁).WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c.toBC
      (.mutBorrow β τ_f τ_p₁))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁))
    (hvis : c.VisibleAlong P₂) (hrM : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hManc : Env.AnchorV_m434B Γ Ω α) (hcf : Env.ArbContentCF_m423B Γ Ω pos P₁ c P₂)
    (Ht : Prop) (hHt : Ht → ∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, g ∉ Ω.hidden)
    {H : Lifetime → Prop}
    (hancH : ∀ γ : Option Lifetime, BC.LftLe (Env.hctx Γ Ω) γ α → (∀ g, γ = some g → ¬ H g) →
      BC.LftDead (Env.hctx Γ Ω) γ)
    (HtA : Prop) (hHtA : HtA → ∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, ¬ H g) :
    (∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') ∨
      Env.ArbCFStuck_m434B D Δ Γ Ω HtA root P₁ c β τ_f τ_p₁ P₂
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  classical
  have hD : D.WellFormed := hwf.declsWf
  have hR : c.LoanSpineAlong false P₂ := Value.VisibleAlong.loanSpine P₂ hvis
  have hwfF : ∀ Q S y, P₂ = Q ++ S → Read c Q y → y.toBC.WellFormed D Δ.toBC := by
    intro Q S y hQS hy
    have hvQ : c.VisibleAlong Q := ((Read.visibleAlong_append hy S).mp (hQS ▸ hvis)).1
    have hyw := Value.WellFormed.read_at_spine hy hcwf
      (Value.LoanSpineAlong.foldedSpine Q (Value.VisibleAlong.loanSpine Q hvQ))
    exact (hyw.weak hD).toBCWF
  have hxfP : ∀ {R T : PathElems}, P₂ = R ++ T → ∀ c',
      Env.ArbContentXF_m431B D Δ Γ Ω pos P₁ c c' R := by
    intro R T hRT c'
    have hcf' : Env.ArbContentCF_m423B Γ Ω pos P₁ c (R ++ T) := by
      rw [← hRT]
      exact hcf
    exact Env.ArbContentXF_m431B.of_cf hcf'.prefix
  rcases Value.drInvX_m431B (P₂.length + 1) P₂ (Nat.lt_succ_self _) hR hrM hwfF hsub with
      ⟨Α', u, hcong, hleaf, hnp⟩ |
      ⟨Q₁, e, Q₂, Α', v₁, τ₁, hRe, hcong, hr₁, hs₁, hnp, hst, hnj⟩ |
      ⟨Q₁, Q₂, Α', ℓ', α₀', α', τ_p_0', τ_p', w', β', τ'_p, τ'_c, hRe, hrC, hcong, hnode,
        hodr⟩
  · /- the lockstep reaches `M` -/
    by_cases hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α'
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u
    · obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeafX_m431B hwf hhw hb hcur hQ hrK
        hcong hrM hleaf hok (fun _ c' _ _ => hxfP (T := []) (by simp) c')
      exact .inl ⟨_, h⟩
    /- round m531A: the wrap `W` at `M` re-checks semantically when `M` is forgettable (a dead node
       of a congruence image: Dead-Right) -/
    by_cases hW : (∃ (Α'' : BC.LftSet) (ins : Bool),
        BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins (.mutBorrow α τ_p w.toBC)) ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
          (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) u
    · obtain ⟨hfv, hWu⟩ := hW
      obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_wrapW_m434B hwf hhw hb hcur hQ hrK hR
        hrM hfv (fun c' hw => hcong.rebuild hw (by simpa only [Value.toBC] using hWu))
        (fun c' _ => hxfP (T := []) (by simp) c')
      exact .inl ⟨_, h⟩
    have hW' : ∀ (ℓ₁ : LoanId) (α₀₁ : Lifetime) (α₁ : Option Lifetime) (τ_p_01 τ_p1 : BC.Ty)
        (w₁ : Value), Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w = .mutBorrow ℓ₁ α₀₁ α₁ τ_p_01 τ_p1 w₁ →
        (∃ (Α'' : BC.LftSet) (ins : Bool),
          BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins (.mutBorrow α₁ τ_p1 w₁.toBC)) →
        ¬ BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
          (.mutBorrow (none : Option Lifetime) (.bot τ_p1) (.bot τ_p1)) u := by
      intro ℓ₁ α₀₁ α₁ τ_p_01 τ_p1 w₁ he hf hs
      cases he
      exact hW ⟨hf, hs⟩
    by_cases hu : ∃ (γ : Option Lifetime) (P C : BC.Ty), u = .mutBorrow γ P C
    · /- round m531A: a mutable-borrow image at `M` is a congruence (the Dead-Right one is a leaf);
         at a dead node `W` passes by Dead-Right, so `M` is not forgettable; at a live node the
         region is below `M`'s anchored view, hence hidden -/
      obtain ⟨γ, P, C, rfl⟩ := hu
      have hwn : (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
        simpa only [Value.toBC] using hwfF P₂ [] _ (by simp) hrM
      have hwu : (BC.Ty.mutBorrow γ P C).WellFormed D Δ.toBC := hcong.wellFormed hD hwT
      have hleaf' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow α τ_p w.toBC)
          (.mutBorrow γ P C) := by simpa only [Value.toBC] using hleaf
      have hcls : (BC.LftDead (Env.hctx Γ Ω) γ ∧
          ∀ (ℓ₁ : LoanId) (α₀₁ : Lifetime) (α₁ : Option Lifetime) (τ_p_01 τ_p1 : BC.Ty)
            (w₁ : Value), Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w = .mutBorrow ℓ₁ α₀₁ α₁ τ_p_01 τ_p1 w₁ →
            ¬ ∃ (Α'' : BC.LftSet) (ins : Bool),
              BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins (.mutBorrow α₁ τ_p1 w₁.toBC)) ∨
          ¬ HtA := by
        by_cases hd : BC.LftDead (Env.hctx Γ Ω) γ
        · refine .inl ⟨hd, fun ℓ₁ α₀₁ α₁ τ_p_01 τ_p1 w₁ he hf => ?_⟩
          cases he
          have hcs : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow γ P C) :=
            (hleaf'.toSubtype).toCompat hD hwn
          have hcW := BC.Compat.wImg_m434B (a := α) (BC.Ty.WellFormed.mutBorrow_iff.mp hwn).1
          exact hW ⟨hf, .mutBorrowDeadRight rfl hd (BC.Forgettable.wImg_m434B _ _ _ _)
            (BC.Ty.WellFormed.mutBorrow_iff.mp hwu).1 (.trans (.symm hcW) hcs)⟩
        · rcases BC.SubtypeTF.mutBorrow_inv_m431B hleaf' with ⟨hge, -, -⟩ | ⟨hd', -, -⟩
          · /- the region is hidden, so the stored typing names a hidden lifetime -/
            refine .inr fun hHt' => hd (hancH γ hge fun g hg hgh => ?_)
            subst hg
            exact hHtA hHt' g (hcong.target_lifetimes (by
              simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hgh
          · exact absurd hd' hd
      rcases hcls with ⟨hd, hnf⟩ | hnHt
      · exact .inr ⟨Α', _, hcong, hleaf, hnp, hok, .inl ⟨γ, P, C, rfl, hd, hnf⟩, hW'⟩
      · exact .inr ⟨Α', _, hcong, hleaf, hnp, hok, .inr hnHt, hW'⟩
    by_cases hHt' : HtA
    · obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_wrapTop_m434B hwf hhw hb hcur hQ hrK
        hcong hrM hleaf hnp hu hancH (hHtA hHt') (fun _ c' _ _ => hxfP (T := []) (by simp) c')
      exact .inl ⟨_, h⟩
    · exact .inr ⟨Α', u, hcong, hleaf, hnp, hok, .inr hHt', hW'⟩
  · /- a stop strictly above `M` -/
    by_cases hok : (∃ (ℓ₁ : LoanId) (α₀₁ : Lifetime) (α₁ : Option Lifetime)
        (τ_p_01 τ_p1 : BC.Ty) (w₁ : Value), v₁ = .mutBorrow ℓ₁ α₀₁ α₁ τ_p_01 τ_p1 w₁) ∧
        Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α' v₁ τ₁
    · obtain ⟨⟨ℓ₁, α₀₁, α₁, τ_p_01, τ_p1, w₁, rfl⟩, hok⟩ := hok
      obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeafX_m431B hwf hhw hb hcur hQ hrK
        hcong hr₁ hs₁ hok (fun _ c' _ _ => hxfP hRe c')
      exact .inl ⟨_, h⟩
    /- round m543A: WRAP-V-STOP — every stop has an AWc step -/
    exact .inl (Env.arbStopAll_m543A hwf hhw hb hcur hQ hl hrK hwT hcwf hvis hrM hManc hRe hcong hr₁
      hs₁ hnp hst hnj (fun _ c' _ _ => hxfP hRe c') Ht hHt)
  · /- a crossed borrow related only by Dead-Right -/
    have hnwf := Value.WellFormed.read_at_spine hrC hcwf
      (Value.LoanSpineAlong.foldedSpine Q₁ (hcong.loanSpine false))
    have hwfC : (BC.Ty.mutBorrow α' τ_p' w'.toBC).WellFormed D Δ.toBC := by
      have hCto : (Value.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w').toBC =
          .mutBorrow α' τ_p' w'.toBC := by
        simp [Value.toBC]
      rw [← hCto]
      exact (hnwf.weak hD).toBCWF
    obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwfC hnode hodr
    have hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α'
        (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') (.mutBorrow β' τ'_p τ'_c) :=
      .inr ⟨β', τ'_p, τ'_c, rfl, hodr.1, by simpa only [Value.toBC] using hfB,
        by simpa only [Value.toBC] using hcomp⟩
    obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeafX_m431B hwf hhw hb hcur hQ hrK
      hcong hrC (by simpa only [Value.toBC] using hnode) hok (fun _ c' _ _ => hxfP hRe c')
    exact .inl ⟨_, h⟩

/-- **The outermost hidden-unprotected crossing** (round m531A, AC-1 of the row `arbCurStep_m323I`):
    when the content crosses a hidden-unprotected mutable borrow (outside a fold hiding its chain)
    strictly above the end of `R`, there is such a crossing `Z` at a prefix `R'` of `R` above which
    the content crosses none (`Env.ArbContentCF_m423B` at `R'`). -/
theorem Env.ArbContentCF_m423B.outermost_m531A {Γ : BC.LftCtx} {Ω : Env} {p : Nat}
    {P₁ : PathElems} {c : Value} :
    ∀ (n : Nat) (R : PathElems), R.length < n → ¬ Env.ArbContentCF_m423B Γ Ω p P₁ c R →
      ∃ (R' S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty)
        (u₀ : Value), R = R' ++ S ∧ S ≠ [] ∧ Read c R' (.mutBorrow ℓ β₀ β' σ_0 σ u₀) ∧
        β₀ ∈ Ω.hidden ∧ β₀ ∉ Env.prot Γ Ω ∧
        ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R'⟩ β₀ ∧
        Env.ArbContentCF_m423B Γ Ω p P₁ c R'
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, R, hn, hcf => by
      classical
      have hex : ∃ (R' S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
          (σ_0 σ : BC.Ty) (u₀ : Value), R = R' ++ S ∧ S ≠ [] ∧
          Read c R' (.mutBorrow ℓ β₀ β' σ_0 σ u₀) ∧ β₀ ∈ Ω.hidden ∧ β₀ ∉ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R'⟩ β₀ := by
        by_contra hne
        refine hcf fun R' S ℓ β₀ β' σ_0 σ u₀ hR hS hr hh hp => ?_
        by_contra hi
        exact hne ⟨R', S, ℓ, β₀, β', σ_0, σ, u₀, hR, hS, hr, hh, hp, hi⟩
      obtain ⟨R', S, ℓ, β₀, β', σ_0, σ, u₀, hR, hS, hr, hh, hp, hi⟩ := hex
      by_cases hcf' : Env.ArbContentCF_m423B Γ Ω p P₁ c R'
      · exact ⟨R', S, ℓ, β₀, β', σ_0, σ, u₀, hR, hS, hr, hh, hp, hi, hcf'⟩
      · have hlt : R'.length < n := by
          have hl := congrArg List.length hR
          simp only [List.length_append] at hl
          have hSl : 0 < S.length := List.length_pos_iff.mpr hS
          omega
        obtain ⟨R'', S', ℓ', β₀', β'', σ_0', σ', u₀', hR', hS', hr', hh', hp', hi', hcf''⟩ :=
          Env.ArbContentCF_m423B.outermost_m531A n R' hlt hcf'
        refine ⟨R'', S' ++ S, ℓ', β₀', β'', σ_0', σ', u₀', by rw [hR, hR', List.append_assoc],
          fun he => hS (List.append_eq_nil_iff.mp he).2, hr', hh', hp', hi', hcf''⟩

/-! ### Round m547A: the DEAD-GOOD route with hidden lifetimes hidden above (`HtA⁺`)

`reports/bc3-wA-m547.md` (AC-2a of `reports/bc3-wI-m539.md` cp. 2, for the DEAD-GOOD route of
`Env.SimInvariantCore.arbCurStepX_m431B`): R-XF's DG-3 route reads the hidden-freeness of the stored
typing and of the index only to show that a region met below an anchored view is dead and that the
index filtered by such a view is empty. Both hold when every hidden lifetime of the stored typing
and of the index is hidden by a fold ABOVE the activated reserved borrow (`Env.HidNotAbove_m543A`
false) and has an empty anchor chain: a hidden region below the view of a borrow outside every fold
hiding its chain cannot be hidden above, and a hidden index member below such a view and below such
a lifetime `t` IS `t` (`t`'s chain is empty), which is then hidden above. -/

/-- Proof-only (round m547A): **`g` is hidden by a fold read at a strict prefix of `⟨pos, P₁⟩` and
    its anchor chain is empty.** -/
def Env.HidAboveNC_m547A (Ω : Env) (pos : Nat) (P₁ : PathElems) (g : Lifetime) : Prop :=
  ¬ Env.HidNotAbove_m543A Ω pos P₁ g ∧ Env.chain Ω g = ∅

/-- Proof-only (round m547A): **`HtA⁺`: every hidden lifetime of `τ` is hidden above `⟨pos, P₁⟩`
    with an empty anchor chain** (`HtA` of round m543A, plus the chain clause). Hidden-free types
    satisfy it. -/
def Env.HtAp_m547A (Ω : Env) (pos : Nat) (P₁ : PathElems) (τ : BC.Ty) : Prop :=
  ∀ g ∈ τ.lifetimes, g ∈ Ω.hidden → Env.HidAboveNC_m547A Ω pos P₁ g

/-- `HtA⁺` gives round m543A's `HtA`. -/
theorem Env.HtAp_m547A.htA {Ω : Env} {pos : Nat} {P₁ : PathElems} {τ : BC.Ty}
    (h : Env.HtAp_m547A Ω pos P₁ τ) : ∀ g ∈ τ.lifetimes, ¬ Env.HidNotAbove_m543A Ω pos P₁ g :=
  fun g hg hn => (h g hg hn.1).1 hn

/-- Proof-only (round m547A): **`IdxA⁺`: every hidden member of the index `Α` is hidden above
    `⟨pos, P₁⟩` with an empty anchor chain.** A hidden-free index satisfies it. -/
def Env.IdxAp_m547A (Ω : Env) (pos : Nat) (P₁ : PathElems) (Α : BC.LftSet) : Prop :=
  ∀ g, some g ∈ Α → g ∈ Ω.hidden → Env.HidAboveNC_m547A Ω pos P₁ g

/-- Proof-only (round m547A): **every hidden member of the index `Α` is below a hidden lifetime
    satisfying `G`** in `Γ^Ω`. -/
def Env.IdxBelow_m547A (Γ : BC.LftCtx) (Ω : Env) (G : Lifetime → Prop) (Α : BC.LftSet) : Prop :=
  ∀ g, some g ∈ Α → g ∈ Ω.hidden →
    ∃ t, G t ∧ t ∈ Ω.hidden ∧ BC.LftLe (Env.hctx Γ Ω) (some g) (some t)

namespace Env.IdxBelow_m547A

theorem of_idx {Γ : BC.LftCtx} {Ω : Env} {G : Lifetime → Prop} {Α : BC.LftSet}
    (h : ∀ g, some g ∈ Α → g ∈ Ω.hidden → G g) : Env.IdxBelow_m547A Γ Ω G Α :=
  fun g hg hgh => ⟨g, h g hg hgh, hgh, .refl⟩

/-- A filter keeps the property (a hidden lifetime is below hidden ones only). -/
theorem filterLe {Γ : BC.LftCtx} {Ω : Env} (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅)
    {G : Lifetime → Prop} {Α : BC.LftSet} (h : Env.IdxBelow_m547A Γ Ω G Α) (α : Option Lifetime) :
    Env.IdxBelow_m547A Γ Ω G (BC.LftSet.filterLe (Env.hctx Γ Ω) α Α) := by
  intro g hg hgh
  cases α with
  | none => simp [BC.LftSet.filterLe] at hg
  | some a =>
      simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter, Option.some.injEq] at hg
      obtain ⟨γ, ⟨-, -, b, hb, hγb⟩, rfl⟩ := hg
      have hbh : b ∈ Ω.hidden := by
        rcases Env.hctx_lftLe_hidden_up hhw hγb γ rfl hgh with he | ⟨z, hz, hzh, -⟩
        · cases he
          exact hgh
        · cases hz
          exact hzh
      obtain ⟨t, ht, hth, hbt⟩ := h b hb hbh
      exact ⟨t, ht, hth, .trans hγb hbt⟩

/-- Inserting a lifetime satisfying `G` when hidden keeps the property. -/
theorem ins {Γ : BC.LftCtx} {Ω : Env} {G : Lifetime → Prop} {Α : BC.LftSet}
    (h : Env.IdxBelow_m547A Γ Ω G Α) {β : Option Lifetime}
    (hβ : ∀ g, β = some g → g ∈ Ω.hidden → G g) :
    Env.IdxBelow_m547A Γ Ω G (insert β Α) := by
  intro g hg hgh
  rcases Finset.mem_insert.mp hg with he | hg
  · exact ⟨g, hβ g he.symm hgh, hgh, .refl⟩
  · exact h g hg hgh

end Env.IdxBelow_m547A

/-- **The lockstep segment's index keeps `Env.IdxBelow_m547A`** when the hidden lifetimes of its
    target satisfy `G` (`hidFree_m431B`'s twin). -/
theorem Value.DrCongrL_m301B.idxBelow_m547A {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {G : Lifetime → Prop} {Α Α' : BC.LftSet}
    {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.DrCongrL_m301B D Δ (Env.hctx Γ Ω) Α v τ P Α' u)
    (hΑ : Env.IdxBelow_m547A Γ Ω G Α) (hτ : ∀ g ∈ τ.lifetimes, g ∈ Ω.hidden → G g) :
    Env.IdxBelow_m547A Γ Ω G Α' := by
  induction h with
  | nil => exact hΑ
  | box _ ih => exact ih hΑ fun g hg => hτ g (by simpa [BC.Ty.lifetimes] using hg)
  | @mutBorrow Α _ _ _ α _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact ih (hΑ.filterLe hhw α) fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])
  | tuple _ hτi _ _ _ ih =>
      refine ih hΑ fun g hg => hτ g ?_
      simp only [BC.Ty.lifetimes]
      exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hτi, hg⟩)
  | cons _ hτi _ _ _ _ _ _ ih =>
      refine ih hΑ fun g hg => hτ g ?_
      simp only [BC.Ty.lifetimes]
      exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hτi, hg⟩)
  | fakeMutLoan _ _ ih => exact ih hΑ fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])
  | shrLoanHidden _ ih => exact ih hΑ hτ
  | @shrLoanVis Α _ _ _ β _ _ _ _ _ _ ih =>
      refine ih (hΑ.ins ?_) fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])
      rintro g rfl
      exact hτ g (by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  | fmlDead _ _ ih => exact ih hΑ hτ
  | @resLoan Α _ _ _ _ α _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact ih (hΑ.filterLe hhw α) fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])
  | iteThen _ _ ih => exact ih hΑ fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])
  | iteElse _ _ ih => exact ih hΑ fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])

/-- **A peel's index keeps `Env.IdxBelow_m547A`.** -/
theorem BC.Ty.PeelR_m431B.idxBelow_m547A {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {G : Lifetime → Prop} {Α Α' : BC.LftSet} {u u' : BC.Ty}
    (h : BC.Ty.PeelR_m431B D Δ (Env.hctx Γ Ω) Α u Α' u')
    (hΑ : Env.IdxBelow_m547A Γ Ω G Α) (hu : ∀ g ∈ u.lifetimes, g ∈ Ω.hidden → G g) :
    Env.IdxBelow_m547A Γ Ω G Α' := by
  induction h with
  | nil => exact hΑ
  | mutLoan _ ih => exact ih hΑ fun g hg => hu g (by simp [BC.Ty.lifetimes, hg])
  | @shrLoan Α _ α _ _ _ ih =>
      refine ih (hΑ.ins ?_) fun g hg => hu g (by simp [BC.Ty.lifetimes, hg])
      rintro g rfl
      exact hu g (by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  | resLoan _ _ _ _ _ _ ih =>
      refine ih hΑ fun g hg => hu g ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hg ⊢
      tauto
  | resBorrow _ _ ih =>
      refine ih hΑ fun g hg => hu g ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hg ⊢
      tauto

/-- **The extended lockstep's index keeps `Env.IdxBelow_m547A`.** -/
theorem Value.LockX_m431B.idxBelow_m547A {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {G : Lifetime → Prop} {Α Α' : BC.LftSet}
    {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.LockX_m431B D Δ (Env.hctx Γ Ω) Α v τ P Α' u)
    (hΑ : Env.IdxBelow_m547A Γ Ω G Α) (hτ : ∀ g ∈ τ.lifetimes, g ∈ Ω.hidden → G g) :
    Env.IdxBelow_m547A Γ Ω G Α' := by
  induction h with
  | seg hc => exact hc.idxBelow_m547A hhw hΑ hτ
  | peel hc _ hpe _ ih =>
      have hu₁ : ∀ g ∈ _, g ∈ Ω.hidden → G g := fun g hg => hτ g (hc.target_lifetimes_m431B hg)
      exact ih (hpe.idxBelow_m547A (hc.idxBelow_m547A hhw hΑ hτ) hu₁)
        fun g hg => hu₁ g (hpe.lifetimes_sub hg)
  | joint hc _ _ hj _ ih =>
      have hu₁ : ∀ g ∈ _, g ∈ Ω.hidden → G g := fun g hg => hτ g (hc.target_lifetimes_m431B hg)
      exact ih (hc.idxBelow_m547A hhw hΑ hτ) fun g hg => hu₁ g (hj.lifetimes_sub hg)

/-- **IDX under `HtA⁺`: the filter below the view of a borrow outside every fold hiding its chain is
    empty** (round m547A; `Env.filterLe_empty_m431B` with `Env.IdxBelow_m547A`): a live `γ ≤ view`
    is hidden (`Env.anchorTri_m431B`), so is the index member above it, which is below a hidden
    lifetime `t` hidden above with an empty chain, so `γ = t`, and `γ ≤ α₀` makes the borrow
    IFHC. -/
theorem Env.filterLe_emptyH_m547A {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {pos : Nat} {P₁ : PathElems}
    {Α : BC.LftSet} (hΑ : Env.IdxBelow_m547A Γ Ω (Env.HidAboveNC_m547A Ω pos P₁) Α)
    {α : Option Lifetime} (hv : Env.ViewUnprot_m431B Γ Ω α) {α₀ : Lifetime}
    (hle : BC.LftLe (Env.hctx Γ Ω) α (some α₀)) {T : PathElems}
    (hch : ¬ Ω.InsideFoldedHidingChain ⟨pos, P₁ ++ T⟩ α₀) :
    BC.LftSet.filterLe (Env.hctx Γ Ω) α Α = ∅ := by
  rcases hv with rfl | ⟨a, rfl, ha, hap⟩
  · rfl
  · ext g
    simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter, Finset.notMem_empty,
      iff_false, not_exists, not_and]
    intro γ ⟨hγ, hγa, b, hb, hγb⟩ _
    rcases Env.anchorTri_m431B hhw hγa ha hap with hd | ⟨γ', he, hγh, -⟩
    · cases hd with
      | dead he' hn => cases he'; exact hn hγ
      | emptyDead he' => cases he'
    · obtain rfl : γ = γ' := Option.some.inj he
      have hbh : b ∈ Ω.hidden := by
        rcases Env.hctx_lftLe_hidden_up hhw hγb γ rfl hγh with he | ⟨z, hz, hzh, -⟩
        · cases he
          exact hγh
        · cases hz
          exact hzh
      obtain ⟨t, ⟨hna, hct⟩, hth, hbt⟩ := hΑ b hb hbh
      have hγt : γ = t := by
        rcases Env.hctx_lftLe_hidden_chain hhw (BC.LftLe.trans hγb hbt) hγh with h | h
        · exact h
        · rw [hct] at h
          simp at h
      subst hγt
      have hab : ∃ (Pf : PathElems) (e : PathElem) (S : PathElems) (Tau : String) (n : Nat)
          (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
          (ζ : Option Lifetime) (φ : Bool), P₁ = Pf ++ e :: S ∧
          EnvRead Ω ⟨pos, Pf⟩ (.adt Tau n false αs τs υs ηs ζ φ) ∧ γ ∈ ηs := by
        by_contra hn
        exact hna ⟨hth, hn⟩
      obtain ⟨Pf, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hrf, hgη⟩ := hab
      refine hch ⟨⟨pos, Pf⟩, e, S ++ T, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, by simp, hrf, ?_⟩
      rcases Env.hctx_lftLe_hidden_chain hhw (BC.LftLe.trans hγa hle) hγh with h | hc
      · exact .inl (h ▸ hgη)
      · exact .inr ⟨γ, hgη, hc⟩

/-- **R-XF's crossing fact under `HtA⁺`** (round m547A; `Env.ArbContentXF_m431B.of_lockstep` with
    `Env.HtAp_m547A` in place of the hidden-free stored typing): a hidden-unprotected crossing off
    every fold hiding its chain is passed by a congruence at a DEAD node (a region below its view is
    dead or hidden, and a hidden one of the stored typing is hidden above,
    `Env.AnchorV_m434B.above_m543A`), with its dead clause (DEAD-GOOD) and the filtered index empty
    (`Env.filterLe_emptyH_m547A`). -/
theorem Env.ArbContentXF_m431B.of_lockstepH_m547A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat} {x : String}
    {root : Value} {P₁ : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c)) {Αc : BC.LftSet}
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) Αc) {Α Α' : BC.LftSet} {τ u : BC.Ty}
    {R : PathElems}
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) Α c τ R Α' u)
    (hg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) τ)
    (hT : Env.HtAp_m547A Ω p P₁ τ) (hΑ : Env.IdxAp_m547A Ω p P₁ Α) {nd c' : Value}
    (hw : Write c R nd c') (hs : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC u) :
    Env.ArbContentXF_m431B D Δ Γ Ω p P₁ c c' R := by
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  intro R' S ℓ β₀ β' σ_0 σ u₀ u₀' hR hS hr hr' hh hp hch G hG _
  subst hR
  have hlsS : (Value.mutBorrow ℓ β₀ β' σ_0 σ u₀).LoanSpineAlong false S :=
    Value.LoanSpineAlong.read_suffix R' (hcong.loanSpine false) hr
  have hfR' : c.FoldedSpineAlong R' := ((Value.FoldedSpineAlong.append_iff_tuD hr).mp
    (Value.LoanSpineAlong.foldedSpine _ (hcong.loanSpine false))).1
  have hZle : BC.LftLe (Env.hctx Γ Ω) β' (some β₀) := (Value.WellFormed.read_at_spine hr hcwf hfR').1
  cases S with
  | nil => exact absurd rfl hS
  | cons e S' =>
      have he : e = .deref := by
        cases e with
        | deref => rfl
        | _ => simp [Value.LoanSpineAlong] at hlsS
      subst he
      obtain ⟨Α₁, u₁, Α₂, γ, p', c'', hL, hpe, hge, hp', hin⟩ := hcong.crossMB R' S' rfl hr
      obtain ⟨m, m', hrm, hwm, hwc⟩ := Write.split hw
      cases Read.det hrm hr
      obtain ⟨ch, ch', hch', hwch, hwe⟩ := Write.cons_split_m301B hwm
      simp only [Value.childAt, Option.some.injEq] at hch'
      subst hch'
      cases Write.det hwe (.derefMutBorrow rfl rfl rfl (.base rfl rfl))
      have hrc' := hwc.readback
      cases Read.det hrc' hr'
      have hreb := hin.rebuild hwch hs
      have hu₁ : u₁.lifetimes ⊆ τ.lifetimes := hL.target_lifetimes
      have hΑ₂ : Env.IdxBelow_m547A Γ Ω (Env.HidAboveNC_m547A Ω p P₁) Α₂ :=
        hpe.idxBelow_m547A (hL.idxBelow_m547A hhw.2.1 (.of_idx hΑ) hT) fun g hg => hT g (hu₁ hg)
      have hEX : EnvRead Ω ⟨p, P₁ ++ .loan :: R'⟩ (.mutBorrow ℓ β₀ β' σ_0 σ u₀) :=
        .base hl (hrK.append (Read.cons_iff.mpr ⟨c, rfl, hr⟩))
      have hv := Env.viewUnprot_m431B hwf hhw hEX hh hp
      rw [Env.filterLe_emptyH_m547A hhw.2.1 hΑ₂ hv hZle hch] at hreb
      have hd := (Env.AnchorV_m434B.of_viewUnprot hhw.2.1 hv).above_m543A hhw.2.1 hZle hch γ hge
        (by
          rintro g rfl
          exact hT.htA g ((hpe.lifetimes_sub.trans hu₁) (by
            simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])))
      have hcl := hL.deadClause hpe hg hd
      exact crossFact_deadGood_m431B hp' hcl hreb G hG

/-- **R-XF's route under `HtA⁺` has no residue** (round m547A, `reports/bc3-wA-m547.md`): at a
    failing ARB-direct subject `M` (current frame, `α₀` hidden-unprotected, off every fold hiding its
    chain) whose activated reserved borrow has a DEAD-GOOD stored typing satisfying `HtA⁺`
    (`Env.HtAp_m547A`) from an index whose hidden members are hidden above too (`Env.IdxAp_m547A`),
    an AWc step exists: the lockstep's leaves and
    Dead-Right crossings are wrapped (`of_arbLeafX_m431B`, crossing facts by
    `Env.ArbContentXF_m431B.of_lockstepH_m547A`), a congruence image at `M` is at a dead node with
    its dead clause and an empty filtered index, which gives (R) (refuted by `hnt`), any other image
    at `M` is wrapped by `W` (`of_wrapTop_m434B` with `Env.HidNotAbove_m543A`), and a stop by
    WRAP-V-STOP (`Env.arbStopAll_m543A`). -/
theorem Env.arbDG3H_m547A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {pos : Nat} {x : String} {root : Value} {P₁ P₂ : PathElems} {a : Option Lifetime}
    {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[pos]? = some (.named x, root)) (hcur : pos < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong P₁) (hl : Ω.lookup pos = some root)
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hwT : (BC.Ty.mutBorrow β τ_f τ_p₁).WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c.toBC
      (.mutBorrow β τ_f τ_p₁))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁))
    (hvis : c.VisibleAlong P₂) (hrM : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hαh : α₀ ∈ Ω.hidden) (hαp : α₀ ∉ Env.prot Γ Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain ⟨pos, P₁ ++ .loan :: P₂⟩ α₀)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    (hg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) (.mutBorrow β τ_f τ_p₁))
    (hT : Env.HtAp_m547A Ω pos P₁ (.mutBorrow β τ_f τ_p₁))
    (hΑ : Env.IdxAp_m547A Ω pos P₁ (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁)) :
    ∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω' := by
  classical
  have hD : D.WellFormed := hwf.declsWf
  have hEM : EnvRead Ω ⟨pos, P₁ ++ .loan :: P₂⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl (hrK.append (Read.cons_iff.mpr ⟨c, rfl, hrM⟩))
  have hv := Env.viewUnprot_m431B hwf hhw hEM hαh hαp
  have hManc : Env.AnchorV_m434B Γ Ω α := Env.AnchorV_m434B.of_viewUnprot hhw.2.1 hv
  have hMle : BC.LftLe (Env.hctx Γ Ω) α (some α₀) :=
    (Value.WellFormed.read_at_spine hrM hcwf (Value.LoanSpineAlong.foldedSpine P₂
      (Value.VisibleAlong.loanSpine P₂ hvis))).1
  have hMancA := Env.AnchorV_m434B.above_m543A hhw.2.1 (P₁ := P₁) (T := .loan :: P₂) hManc hMle hch
  have hxf : ∀ {R : PathElems} {Α' : BC.LftSet} {u : BC.Ty},
      Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c
        (.mutBorrow β τ_f τ_p₁) R Α' u →
      ∀ nd c', Write c R nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC u →
        Env.ArbContentXF_m431B D Δ Γ Ω pos P₁ c c' R :=
    fun hcong _ _ hw hs =>
      Env.ArbContentXF_m431B.of_lockstepH_m547A hwf hhw hb hrK hcwf hcong hg hT hΑ hw hs
  have hR : c.LoanSpineAlong false P₂ := Value.VisibleAlong.loanSpine P₂ hvis
  have hwfF : ∀ Q S y, P₂ = Q ++ S → Read c Q y → y.toBC.WellFormed D Δ.toBC := by
    intro Q S y hQS hy
    have hvQ : c.VisibleAlong Q := ((Read.visibleAlong_append hy S).mp (hQS ▸ hvis)).1
    have hyw := Value.WellFormed.read_at_spine hy hcwf
      (Value.LoanSpineAlong.foldedSpine Q (Value.VisibleAlong.loanSpine Q hvQ))
    exact (hyw.weak hD).toBCWF
  rcases Value.drInvX_m431B (P₂.length + 1) P₂ (Nat.lt_succ_self _) hR hrM hwfF hsub with
      ⟨Α', u, hcong, hleaf, hnp⟩ |
      ⟨Q₁, e, Q₂, Α', v₁, τ₁, hRe, hcong, hr₁, hs₁, hnp, hst, hnj⟩ |
      ⟨Q₁, Q₂, Α', ℓ', α₀', α', τ_p_0', τ_p', w', β', τ'_p, τ'_c, hRe, hrC, hcong, hnode,
        hodr⟩
  · /- the lockstep reaches `M` -/
    by_cases hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α'
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u
    · obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeafX_m431B hwf hhw hb hcur hQ hrK
        hcong hrM hleaf hok (hxf hcong)
      exact ⟨_, h⟩
    by_cases hu : ∃ (γ : Option Lifetime) (P C : BC.Ty), u = .mutBorrow γ P C
    · exfalso
      obtain ⟨γ, P, C, rfl⟩ := hu
      have hleaf' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow α τ_p w.toBC)
          (.mutBorrow γ P C) := by simpa only [Value.toBC] using hleaf
      rcases BC.SubtypeTF.mutBorrow_inv_m431B hleaf' with ⟨hge, hc, hp⟩ | ⟨hd, hf, hcomp⟩
      · /- DG-3 at `M`: the congruence at a dead node gives (R) -/
        have hdγ := hMancA γ hge (by
          rintro g rfl
          exact hT.htA g (hcong.target_lifetimes (by
            simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])))
        have hcl := hcong.deadClause .nil hg hdγ
        have hΑ' := hcong.idxBelow_m547A hhw.2.1 (.of_idx hΑ) hT
        rw [Env.filterLe_emptyH_m547A hhw.2.1 hΑ' hv hMle hch] at hc
        exact hnt (BC.Subtype.trans (BC.Subtype.trans hc hcl) hp)
      · exact hok (.inr ⟨γ, P, C, rfl, hd, by simpa only [Value.toBC] using hf,
          by simpa only [Value.toBC] using hcomp⟩)
    · obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_wrapTop_m434B hwf hhw hb hcur hQ hrK
        hcong hrM hleaf hnp hu (H := Env.HidNotAbove_m543A Ω pos P₁) hMancA hT.htA (hxf hcong)
      exact ⟨_, h⟩
  · /- a stop strictly above `M` -/
    by_cases hok : (∃ (ℓ₁ : LoanId) (α₀₁ : Lifetime) (α₁ : Option Lifetime)
        (τ_p_01 τ_p1 : BC.Ty) (w₁ : Value), v₁ = .mutBorrow ℓ₁ α₀₁ α₁ τ_p_01 τ_p1 w₁) ∧
        Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α' v₁ τ₁
    · obtain ⟨⟨ℓ₁, α₀₁, α₁, τ_p_01, τ_p1, w₁, rfl⟩, hok⟩ := hok
      obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeafX_m431B hwf hhw hb hcur hQ hrK
        hcong hr₁ hs₁ hok (hxf hcong)
      exact ⟨_, h⟩
    · exact Env.arbStopAll_m543A hwf hhw hb hcur hQ hl hrK hwT hcwf hvis hrM hManc hRe hcong hr₁
        hs₁ hnp hst hnj (hxf hcong) False False.elim
  · /- a crossed borrow related only by Dead-Right -/
    have hnwf := Value.WellFormed.read_at_spine hrC hcwf
      (Value.LoanSpineAlong.foldedSpine Q₁ (hcong.loanSpine false))
    have hwfC : (BC.Ty.mutBorrow α' τ_p' w'.toBC).WellFormed D Δ.toBC := by
      have hCto : (Value.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w').toBC =
          .mutBorrow α' τ_p' w'.toBC := by
        simp [Value.toBC]
      rw [← hCto]
      exact (hnwf.weak hD).toBCWF
    obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwfC hnode hodr
    have hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α'
        (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') (.mutBorrow β' τ'_p τ'_c) :=
      .inr ⟨β', τ'_p, τ'_c, rfl, hodr.1, by simpa only [Value.toBC] using hfB,
        by simpa only [Value.toBC] using hcomp⟩
    obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeafX_m431B hwf hhw hb hcur hQ hrK
      hcong hrC (by simpa only [Value.toBC] using hnode) hok (hxf hcong)
    exact ⟨_, h⟩

/-- Proof-only (round m434B): **what is left of a failing current-frame ARB-direct subject `M` when
    no AWc step is found** (R-XF's `Env.ArbCurResidueX_m431B`, narrowed): the activated reserved
    borrow `ARB(a, τ_p₁, β, τ_f, c)` of the subject's path and one of
    * (CR / HDR / IDX) the binding is not an endable entry root (no DEAD-GOOD) — round m491A: and no
      dead-good node lies at a visible prefix of the ARB's path (`Env.TrigGVis_m471B`) —, or the stored typing
      names a hidden lifetime, or the index at the ARB does (both BC-invisible only:
      `Env.arbVisible_noHdrIdx_m431B`) — AND the content crosses a hidden-unprotected mutable
      borrow above `M` (outside a fold hiding its chain), or the crossing-free route is stuck
      (`Env.ArbCFStuck_m434B`: an image at `M` that is a mutable-borrow type other than Dead-Right
      — DG-3 needs DEAD-GOOD and a hidden-free index —, or any non-leaf image there when the stored
      typing names a hidden lifetime; or a stuck stop);
    * (STUCK′) a stop strictly above `M` where no AWc route applies (`Env.ArbStopStuck_m434B` with
      all routes available): WRAP-MB blocked, and the first anchored mutable borrow below the stop
      preceded by a reserved loan with a current (RL) or by a borrow whose promise names a hidden
      lifetime (NF).
    Every other state has an AWc step (`Env.SimInvariantCore.arbCurStepS_m434B`). Round m543A
    (`reports/bc3-wA-m543.md`, S3 of `reports/bc3-wC-m542.md`): the (STUCK′) disjunct and the stop
    clause of `Env.ArbCFStuck_m434B` are DELETED — at every stop of the lockstep an AWc step exists
    (WRAP-V-STOP, `Env.arbStopAll_m543A`); and the reached-subject clause's hidden-free test is `HtA`.
    What is left is the reached-subject clause (X-i) only. Round m547A (`reports/bc3-wA-m547.md`):
    the HDR disjunct is `¬ HtA⁺` (`Env.HtAp_m547A`: a hidden lifetime of the stored typing NOT hidden
    by a fold above the ARB, or hidden above with a non-empty anchor chain) and the IDX disjunct is
    `¬ IdxA⁺` (`Env.IdxAp_m547A`: the same of a hidden member of the index) — at a DEAD-GOOD stored
    typing (`Env.TrigGVis_m471B`) with `HtA⁺` and `IdxA⁺` the DEAD-GOOD route has no residue
    (`Env.arbDG3H_m547A`). -/
def Env.ArbCurResidueS_m434B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω₀ Ω : Env) (π_b : Path) : Prop :=
  ∃ (x : String) (root : Value) (P₁ P₂ : PathElems) (a : Option Lifetime) (τ_p₁ : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
    Ω.bindings[π_b.pos]? = some (.named x, root) ∧ π_b.projs = P₁ ++ .loan :: P₂ ∧
    root.RevealableAlong P₁ ∧ Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c) ∧
    c.VisibleAlong P₂ ∧
    ((((¬ Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∧
        ¬ Env.TrigGVis_m471B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) root P₁) ∨
        ¬ Env.HtAp_m547A Ω π_b.pos P₁ (.mutBorrow β τ_f τ_p₁) ∨
        ¬ Env.IdxAp_m547A Ω π_b.pos P₁
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root P₁)) ∧
      ((∃ (R' S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
          (w : Value), P₂ = R' ++ S ∧ S ≠ [] ∧ Read c R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
          α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot (Γ.endLifetimes Alpha) Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨π_b.pos, P₁ ++ .loan :: R'⟩ α₀ ∧
          Env.ArbContentCF_m423B (Γ.endLifetimes Alpha) Ω π_b.pos P₁ c R' ∧
          Env.ArbCFStuck_m434B D Δ (Γ.endLifetimes Alpha) Ω
            (∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, ¬ Env.HidNotAbove_m543A Ω π_b.pos P₁ g)
            root P₁ c β τ_f τ_p₁ R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∨
        ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
          Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
          Env.ArbCFStuck_m434B D Δ (Γ.endLifetimes Alpha) Ω
            (∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, ¬ Env.HidNotAbove_m543A Ω π_b.pos P₁ g)
            root P₁ c β τ_f τ_p₁ P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))))

/-- **The STUCK closures at a failing current-frame ARB-direct subject** (round m434B): R-XF's
    dispatch `Env.SimInvariantCore.arbCurStepX_m431B`; on its CR / HDR / IDX residue the
    crossing-free route (`Env.arbCF_m434B`); on its (STUCK) residue: the image at `M`
    (RightForget / shared Dead-Right: m421C's RightForget at `M`) is wrapped by `W`
    (`of_wrapTop_m434B`, `M`'s view is hidden-unprotected, hence anchored); a stop by
    `Env.arbStop_m434B` (WRAP-MB below a forget-shaped stop — m421C's ⊥-stop, crate SB —, else the
    replacement at the first anchored mutable borrow below it). Left: `Env.ArbCurResidueS_m434B`.
    Round m547A: the dispatch no longer calls R-XF's `arbCurStepX_m431B`; at a G_vis activated
    reserved borrow (`Env.TrigGVis_m471B`, DEAD-GOOD stored typing) whose stored typing satisfies
    `HtA⁺` (`Env.HtAp_m547A`) from an index satisfying `IdxA⁺` (`Env.IdxAp_m547A`) it runs the
    DEAD-GOOD route under them (`Env.arbDG3H_m547A`, no residue: it contains R-XF's route and the
    STUCK closures); otherwise (CR, `¬ HtA⁺`, `¬ IdxA⁺`) the crossing-free route at `M` or at the
    outermost crossing `Z`. -/
theorem Env.SimInvariantCore.arbCurStepS_m434B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env}
    (hinv : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot (Γ.endLifetimes Alpha) Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain π_b α₀)
    (hcur : π_b.pos < Ω.curFrame.bindings.length) (harb : Ω.ArbDirectPath_m140D π_b)
    (hnt : ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ w τ_p) :
    (∃ Ω', Env.PostWalkStepAWc_m419I D Δ (Γ.endLifetimes Alpha) Ω Ω') ∨
      Env.ArbCurResidueS_m434B D Δ Γ Alpha Ω₀ Ω π_b := by
  classical
  set Γ' := Γ.endLifetimes Alpha with hΓ'
  have hwf : Env.WellFormedAndLive D Δ Γ' Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ' Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨x, root, P₁, P₂, a, τ_p₁, β, τ_f, c, hb, hπ, hrev, hrK, hvis⟩ := harb
  obtain ⟨pos, projs⟩ := π_b
  simp only at hπ hb hcur
  subst hπ
  have hl : Ω.lookup pos = some root := by simp [Env.lookup, hb]
  have hrr : Read root (P₁ ++ .loan :: P₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    obtain ⟨hl', hrd⟩ := hr
    rw [hl] at hl'
    cases hl'
    exact hrd
  obtain ⟨m, hm, hmr⟩ := hrr.split
  cases Read.det hm hrK
  obtain ⟨c₁, hc₁, hrM⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  have hQ := Value.RevealableAlong.foldedSpine_m140D P₁ hrev
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hbw, hwfc, hty⟩ := hwfK
  have hcwf : c.WellFormed D Δ (Env.hctx Γ' Ω) (Value.alphaAt (Env.hctx Γ' Ω) ∅ root P₁) := by
    simpa only [Value.alphaAt] using hwfc
  have hwfcB : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ' Ω) (Value.alphaAt (Env.hctx Γ' Ω) ∅ root P₁)
      c.toBC (.mutBorrow β τ_f τ_p₁) :=
    BC.Subtype.toTransFree hD hwfcB hty
  obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  have hwT : (BC.Ty.mutBorrow β τ_f τ_p₁).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm, hwf', hwp, hβc⟩
  have hαh : α₀ ∈ Ω.hidden := List.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1
  have hαp : α₀ ∉ Env.prot Γ' Ω := (Finset.mem_sdiff.mp hα).2
  have hv := Env.viewUnprot_m431B hwf hhw hr hαh hαp
  have hManc : Env.AnchorV_m434B Γ' Ω α := Env.AnchorV_m434B.of_viewUnprot hhw.2.1 hv
  /- round m543A (AC-2a, `HtA`): `M`'s view is anchored also for the hidden lifetimes not hidden by a
     fold above the ARB (`M` is outside every fold hiding its chain) -/
  have hMle : BC.LftLe (Env.hctx Γ' Ω) α (some α₀) :=
    (Value.WellFormed.read_at_spine hrM hcwf (Value.LoanSpineAlong.foldedSpine P₂
      (Value.VisibleAlong.loanSpine P₂ hvis))).1
  have hMancA := Env.AnchorV_m434B.above_m543A hhw.2.1 (P₁ := P₁) (T := .loan :: P₂) hManc hMle hch
  /- the crossing-free route at CR / ¬HtA⁺ / IDX -/
  have hcfRoute : ∀ hc : (¬ Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∧
        ¬ Env.TrigGVis_m471B D Δ (Env.hctx Γ' Ω) root P₁) ∨
      ¬ Env.HtAp_m547A Ω pos P₁ (.mutBorrow β τ_f τ_p₁) ∨
      ¬ Env.IdxAp_m547A Ω pos P₁ (Value.alphaAt (Env.hctx Γ' Ω) ∅ root P₁),
      (∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ' Ω Ω') ∨
        Env.ArbCurResidueS_m434B D Δ Γ Alpha Ω₀ Ω ⟨pos, P₁ ++ .loan :: P₂⟩ := by
    intro hc
    by_cases hcf : Env.ArbContentCF_m423B Γ' Ω pos P₁ c P₂
    · rcases Env.arbCF_m434B hwf hhw hb hcur hQ hl hrK hwT hsub hcwf hvis hrM hManc hcf
          (∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, g ∉ Ω.hidden) id hMancA
          (∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, ¬ Env.HidNotAbove_m543A Ω pos P₁ g) id
          with h | h
      · exact .inl h
      · exact .inr ⟨x, root, P₁, P₂, a, τ_p₁, β, τ_f, c, hb, rfl, hrev, hrK, hvis,
          ⟨hc, .inr ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hrM, h⟩⟩⟩
    · /- round m531A (AC-1): the crossing-free route at the OUTERMOST hidden-unprotected crossing
         `Z` above `M` (no crossing fact owed above it; its view is anchored) -/
      obtain ⟨R', S, ℓz, αz₀, αz, τz_0, τz, wz, hPS, hS, hrZ, hzh, hzp, hzi, hcfZ⟩ :=
        Env.ArbContentCF_m423B.outermost_m531A (P₂.length + 1) P₂ (Nat.lt_succ_self _) hcf
      have hvisZ : c.VisibleAlong R' := ((Read.visibleAlong_append hrZ S).mp (hPS ▸ hvis)).1
      have hEZ : EnvRead Ω ⟨pos, P₁ ++ .loan :: R'⟩ (.mutBorrow ℓz αz₀ αz τz_0 τz wz) :=
        .base hl (hrK.append (Read.cons_iff.mpr ⟨c, rfl, hrZ⟩))
      have hZanc : Env.AnchorV_m434B Γ' Ω αz :=
        Env.AnchorV_m434B.of_viewUnprot hhw.2.1 (Env.viewUnprot_m431B hwf hhw hEZ hzh hzp)
      have hZle : BC.LftLe (Env.hctx Γ' Ω) αz (some αz₀) :=
        (Value.WellFormed.read_at_spine hrZ hcwf (Value.LoanSpineAlong.foldedSpine R'
          (Value.VisibleAlong.loanSpine R' hvisZ))).1
      have hZancA :=
        Env.AnchorV_m434B.above_m543A hhw.2.1 (P₁ := P₁) (T := .loan :: R') hZanc hZle hzi
      rcases Env.arbCF_m434B hwf hhw hb hcur hQ hl hrK hwT hsub hcwf hvisZ hrZ hZanc hcfZ
          (∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, g ∉ Ω.hidden) id hZancA
          (∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, ¬ Env.HidNotAbove_m543A Ω pos P₁ g) id
          with h | h
      · exact .inl h
      · exact .inr ⟨x, root, P₁, P₂, a, τ_p₁, β, τ_f, c, hb, rfl, hrev, hrK, hvis,
          ⟨hc, .inl ⟨R', S, ℓz, αz₀, αz, τz_0, τz, wz, hPS, hS, hrZ, hzh, hzp, hzi, hcfZ, h⟩⟩⟩
  /- round m491A (P7): a G_vis node above the ARB is a local DEAD-GOOD root (an endable entry root
     is one, at the empty prefix) -/
  by_cases hgv : Env.TrigGVis_m471B D Δ (Env.hctx Γ' Ω) root P₁
  swap
  · exact hcfRoute (.inl ⟨fun hE => hgv (.of_root_m491A (hdg.root_m409B hwf hhw hb hcur hE) P₁),
      hgv⟩)
  /- round m547A: the DEAD-GOOD route runs under `HtA⁺` (every hidden lifetime of the stored typing
     hidden above, with an empty chain) — a hidden-free stored typing satisfies it — and leaves no
     residue (`Env.arbDG3H_m547A`) -/
  by_cases hHA : Env.HtAp_m547A Ω pos P₁ (.mutBorrow β τ_f τ_p₁)
  swap
  · exact hcfRoute (.inr (.inl hHA))
  by_cases hΑ : Env.IdxAp_m547A Ω pos P₁ (Value.alphaAt (Env.hctx Γ' Ω) ∅ root P₁)
  swap
  · exact hcfRoute (.inr (.inr hΑ))
  have hg := hgv.arbStored_m491A hD hrev hrK (hwf.bindingsWf _ hmem) (hhw.2.2.2 _ _ hmem)
    (Env.hiddenLive_of_lookup_hctx hl _)
  exact .inl (Env.arbDG3H_m547A hwf hhw hb hcur hQ hl hrK hwT hsub hcwf hvis hrM hαh hαp hch hnt hg
    hHA hΑ)

end BorrowCheck.LLBCA

end
