module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DescTrack457
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ResLayer444

/-!
# RES-DESC: the tracked field descent THROUGH live reservations (round m518B, RR1 of R-RES)

`reports/bc3-wB-m518.md`; plan R-RES of investigator m515I (`reports/bc3-wI-m515.md`, kernel-checked
scratch `w4/.../Tests/M515I{ResHead,Compose}Scratch.lean`, ported here and refined).

DESC-TRACK (`BC.SubtypeTF.fieldDescTr_m457I`) descends a field typing along the BC image of a
`Value.SLPathFP` path; `Value.SLPathFP`, `BC.Ty.LoanAtFP`, `BC.Ty.TgtAlong_m457I` and
`BC.Ty.LoanReplaceFP` have no reserved-loan step, so every descent-shaped candidate stops at the
first live reservation `RL(true)` of the path. This file composes the descent through any number of
them, at the LLBCα level, with a `Write`-based rebuild (the candidates of the fold pass and of the
End exit are stated by `Write` on `Value.LoanSpineAlong` paths, which DO cross `RL(true)`):

* `BC.SubtypeTF.resHeadTr_m515I` (RES-HEAD, tracked) — the trans-free typing of a reservation's view
  inverted through its target peels: X1 (Refl / Subtype-ReservedLoan congruence: the reservation is
  transparent, `BC.ResX1_m515I`), X2 (Subtype-ReservedLoan-Left, `BC.ResX2_m515I`), or a node
  judgement at the reservation (`BC.SubtypeTF.ArlPreJ`); a RightForget at a DEAD region is a peel.
  Unlike m515I's scratch, no liveness of the loan lifetime is asked (Bot / Dead-Right at the
  reservation are node judgements, refuted by the consumer when the loan lifetime is live,
  `BC.resLoan_not_forg_out_m515I`).
* `Value.LoanSpineAlong.splitRes_m515I` (SPLIT-RES) — a loan spine with no activated node is an
  `SLPathFP` path, or an `SLPathFP` path to a FIRST live reservation, its `.loan`, and a loan spine
  of its current.
* **`Value.resDesc_m515I`** (RES-DESC) — the composite descent along ANY `LoanSpineAlong false`
  path, by strong induction on the path's length: DESC-TRACK on the `SLPathFP` layer, RES-HEAD at the
  crossed reservation, recursion into the current at `filterLe a Α₁` against the target's current.
  Outcome `Value.ResDescOut_m515I`: the end node REACHED, a node judgement at a prefix, or X2 at a
  crossed reservation — each with its target node tracked (`DescTgt`, its lifetimes among the
  field type's, the index `ArlBound`-bounded) and the `Write`-based rebuild.
* `Env.HidBelowViewR_m515I` / `Env.visNoHbvR_core_m515I` — HID-BELOW-VIEW on the composite's reached
  outcome and VIS-NO-HBV's core for it (only the lifetimes and the index bound are read).

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ### RES-HEAD -/

/-- Proof-only (m515I's `X1Data`, round m518B): **X1 at a reservation** (Refl folded in) — the peeled
    target is a reserved-loan type related to the reservation's view `resLoan a p c β f` by the
    Subtype-ReservedLoan congruence: the current `c` is typed against the target's current at
    `filterLe a Α₁`. -/
def ResX1_m515I (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (a : Option Lifetime) (p c : Ty)
    (β : Option Lifetime) (f : Ty) (Α₁ : LftSet) (t₁ : Ty) : Prop :=
  ∃ (a' β' : Option Lifetime) (p' c' f' : Ty),
    t₁ = .resLoan (LftVar.ofOpt a') p' c' (LftVar.ofOpt β') f' ∧
    LftGe Γ a a' ∧ LftLe Γ β β' ∧ SubtypeTF D Δ Γ ∅ p' p ∧
    SubtypeTF D Δ Γ (LftSet.filterLe Γ a Α₁) c c' ∧ SubtypeTF D Δ Γ Α₁ f f' ∧
    Ty.WellFormed D Δ p'

/-- Proof-only (round m518B): **X2 at a reservation** — Subtype-ReservedLoan-Left's data with its
    continuation `mut_loan β f ≤ t₁` (`BC.SubtypeTF.ResLeftAt_m449B`, no peel recorded: the peels
    above are in the composite's rebuild). -/
abbrev ResX2_m515I (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (a : Option Lifetime) (p c : Ty)
    (β : Option Lifetime) (f : Ty) (Α₁ : LftSet) (t₁ : Ty) : Prop :=
  SubtypeTF.ResLeftAt_m449B D Δ Γ Α₁ a p c β f t₁

theorem Ty.sizeOf_pos_m515I (v : Ty) : 0 < sizeOf v := by
  cases v with
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box | tuple | adt
    | cons | bot | fnPtr | symbolic | ifThenElse | variants =>
    simp only [Ty.lit.sizeOf_spec, Ty.variants.sizeOf_spec, Ty.var.sizeOf_spec, Ty.tuple.sizeOf_spec,
      Ty.mutBorrow.sizeOf_spec, Ty.mutLoan.sizeOf_spec, Ty.shrBorrow.sizeOf_spec,
      Ty.shrLoan.sizeOf_spec, Ty.resBorrow.sizeOf_spec, Ty.resLoan.sizeOf_spec,
      Ty.box.sizeOf_spec, Ty.adt.sizeOf_spec, Ty.cons.sizeOf_spec, Ty.bot.sizeOf_spec,
      Ty.fnPtr.sizeOf_spec, Ty.symbolic.sizeOf_spec, Ty.ifThenElse.sizeOf_spec]; omega

theorem sz_res_m515I (x y : Option LftVar) (p c f : Ty) :
    sizeOf (Ty.mutLoan y f) < sizeOf (Ty.resLoan x p c y f) := by
  simp only [Ty.resLoan.sizeOf_spec, Ty.mutLoan.sizeOf_spec]
  have := Ty.sizeOf_pos_m515I p
  omega

theorem sz_rb_m515I (x y : Option LftVar) (p f : Ty) :
    sizeOf (Ty.mutBorrow y f p) < sizeOf (Ty.resBorrow x p y f) := by
  simp only [Ty.resBorrow.sizeOf_spec, Ty.mutBorrow.sizeOf_spec]
  have : 0 < sizeOf x := by
    cases x with
    | none => simp
    | some _ =>
        simp only [Option.some.sizeOf_spec]
        omega
  omega

/-- A live reserved loan is not forgettable outside an indirection (m515I, `ForgetHead`'s
    reserved-loan clause). -/
theorem resLoan_not_forg_out_m515I (hD : D.WellFormed) {Α : LftSet} {a β : Option Lifetime}
    {p c f : Ty} (hw : (Ty.resLoan (LftVar.ofOpt a) p c (LftVar.ofOpt β) f).WellFormed D Δ)
    (hβ : ¬ LftDead Γ β)
    (h : Forgettable D Δ Γ Α false (.resLoan (LftVar.ofOpt a) p c (LftVar.ofOpt β) f)) : False := by
  have hh := h.forgetHead hD hw
  simp only [ForgetHead] at hh
  have hd := hh.2.1.resolve_left (by simp)
  rw [LftVar.toFree?_ofOpt] at hd
  exact hβ hd

/-- **No mutable-loan view re-checks against a LIVE target reservation** (m515I): so no
    de-reservation and no WRAP-V at the reservation re-checks an X1 crossing whose target
    reservation lifetime is live. -/
theorem mutLoan_not_le_liveRes_m515I {Α : LftSet} {ρ a' β : Option Lifetime} {τ p c f : Ty}
    (hρ : ¬ LftDead Γ ρ) (ha : ¬ LftDead Γ a') :
    ¬ SubtypeTF D Δ Γ Α (.mutLoan ρ τ) (.resLoan a' p c β f) := by
  intro h
  cases h with
  | resLoanRight h1 hd =>
      simp only [Ty.resLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h1
      obtain ⟨rfl, -⟩ := h1
      exact ha hd
  | mutLoanDeadLeft h0 h1 hd =>
      simp only [Ty.mutLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, -⟩ := h0
      exact hρ hd
  | _ => simp_all

/-- The current of a reserved-loan type is a target node of it. -/
theorem SubtypeTF.DescTgt_m186B.resCur_m515I {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
    SubtypeTF.DescTgt_m186B D Δ (.resLoan α τ_p τ_c β τ_f) τ_c :=
  ⟨fun _ hw => (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1,
    fun _ hv => (Ty.ValidLifetimes_resLoan.mp hv).2.2.2.1⟩

/-- **RES-HEAD, tracked** (m515I's `resHeadTr`, round m518B: no liveness asked, the node judgements
    kept, a RightForget at a dead region peeled, the target node `DescTgt`-tracked). -/
theorem SubtypeTF.resHeadTr_m515I {a β : Option Lifetime} {p c f : Ty}
    (hwp : p.WellFormed D Δ) :
    ∀ (n : Nat) (Α : LftSet) (t : Ty), sizeOf t < n →
      SubtypeTF D Δ Γ Α (.resLoan (LftVar.ofOpt a) p c (LftVar.ofOpt β) f) t →
      ∃ (Α₁ : LftSet) (t₁ : Ty), (∀ s, SubtypeTF D Δ Γ Α₁ s t₁ → SubtypeTF D Δ Γ Α s t) ∧
        t₁.lifetimes ⊆ t.lifetimes ∧ LftSet.ArlBound Γ Α t Α₁ ∧
        SubtypeTF.DescTgt_m186B D Δ t t₁ ∧
        (ResX1_m515I D Δ Γ a p c β f Α₁ t₁ ∨ ResX2_m515I D Δ Γ a p c β f Α₁ t₁ ∨
          SubtypeTF.ArlPreJ D Δ Γ Α₁ (.resLoan (LftVar.ofOpt a) p c (LftVar.ofOpt β) f) t₁)
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, Α, t, hn, h => by
      have h₀ := h
      cases h with
      | refl he =>
          subst he
          exact ⟨Α, _, fun _ hs => hs, Finset.Subset.refl _, .refl, .refl,
            .inl ⟨a, β, p, c, f, rfl, .refl, .refl, .refl rfl, .refl rfl, .refl rfl, hwp⟩⟩
      | resLoan h0 h1 hge hle hp hc hf hwp' =>
          simp only [Ty.resLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          simp only [LftVar.monadLift_eq_ofOpt]
          exact ⟨Α, _, fun _ hs => hs, Finset.Subset.refl _, .refl, .refl,
            .inl ⟨_, _, _, _, _, rfl, hge, hle, hp, hc, hf, hwp'⟩⟩
      | resLoanLeft h0 hc1 hc2 hsub hce hf hm hwp' =>
          simp only [Ty.resLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
          exact ⟨Α, t, fun _ hs => hs, Finset.Subset.refl _, .refl, .refl,
            .inr (.inl (SubtypeTF.ResLeftAt_m449B.of_resLoanLeft hc1 hc2 hsub hce hf hm hwp'))⟩
      | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hk hf =>
          subst h1
          by_cases hρ : LftDead Γ ρ
          · rw [LftCtx.kill_eq_of_dead hρ] at hk
            subst h0
            obtain ⟨Α₁, t₁, hreb, hl, hB, hdt, hout⟩ := resHeadTr_m515I hwp n _ _
              (by simp only [Ty.mutLoan.sizeOf_spec] at hn; omega) hk
            exact ⟨Α₁, t₁, fun s hs => .mutLoanRight rfl rfl (hreb s hs),
              hl.trans Ty.lifetimes_child_m457I.2.2.1, hB.mono Ty.lifetimes_child_m457I.2.2.1,
              SubtypeTF.DescTgt_m186B.mutLoan.trans hdt, hout⟩
          · subst h0
            exact ⟨Α, _, fun _ hs => hs, Finset.Subset.refl _, .refl, .refl,
              .inr (.inr (.inr (.inl ⟨ρ, τ', by simp only [LftVar.monadLift_eq_ofOpt], hρ, hk, hf⟩)))⟩
      | mutLoanRight h0 h1 hm =>
          subst h0 h1
          obtain ⟨Α₁, t₁, hreb, hl, hB, hdt, hout⟩ := resHeadTr_m515I hwp n _ _
            (by simp only [Ty.mutLoan.sizeOf_spec] at hn; omega) hm
          exact ⟨Α₁, t₁, fun s hs => .mutLoanRight rfl rfl (hreb s hs),
            hl.trans Ty.lifetimes_child_m457I.2.2.1, hB.mono Ty.lifetimes_child_m457I.2.2.1,
            SubtypeTF.DescTgt_m186B.mutLoan.trans hdt, hout⟩
      | shrLoanRight h0 h1 hm =>
          subst h0 h1
          obtain ⟨Α₁, t₁, hreb, hl, hB, hdt, hout⟩ := resHeadTr_m515I hwp n _ _
            (by simp only [Ty.shrLoan.sizeOf_spec] at hn; omega) hm
          refine ⟨Α₁, t₁, fun s hs => .shrLoanRight rfl rfl (hreb s hs),
            hl.trans Ty.lifetimes_child_m457I.2.2.2, ?_,
            SubtypeTF.DescTgt_m186B.shrLoan.trans hdt, hout⟩
          exact LftSet.ArlBound.trans
            (by simpa only [LftVar.monadLift_eq_ofOpt] using LftSet.ArlBound.insert_shrLoan) hB
            Ty.lifetimes_child_m457I.2.2.2
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          subst h1
          obtain ⟨Α₁, t₁, hreb, hl, hB, hdt, hout⟩ := resHeadTr_m515I hwp n _ _
            (Nat.lt_of_lt_of_le (sz_res_m515I _ _ _ _ _) (Nat.le_of_lt_succ hn)) hm
          have hs : ∀ {x β' τ_p τ_c τ_f}, (Ty.mutLoan β' τ_f).lifetimes ⊆
              (Ty.resLoan x τ_p τ_c β' τ_f).lifetimes := by
            intro x β' τ_p τ_c τ_f y hy
            simp only [Ty.lifetimes, Finset.mem_union] at hy ⊢
            rcases hy with hy | hy
            · exact .inl (.inr hy)
            · exact .inr hy
          exact ⟨Α₁, t₁, fun s hs => .resLoanRight rfl hd hc1 hc2 (hreb s hs) hw1 hw2,
            hl.trans hs, hB.mono hs, SubtypeTF.DescTgt_m186B.resLoan.trans hdt, hout⟩
      | resBorrowRight h1 hm hw' =>
          subst h1
          obtain ⟨Α₁, t₁, hreb, hl, hB, hdt, hout⟩ := resHeadTr_m515I hwp n _ _
            (Nat.lt_of_lt_of_le (sz_rb_m515I _ _ _ _) (Nat.le_of_lt_succ hn)) hm
          have hs : ∀ {x β' τ_p τ_f}, (Ty.mutBorrow β' τ_f τ_p).lifetimes ⊆
              (Ty.resBorrow x τ_p β' τ_f).lifetimes := by
            intro x β' τ_p τ_f y hy
            simp only [Ty.lifetimes, Finset.mem_union] at hy ⊢
            tauto
          exact ⟨Α₁, t₁, fun s hs => .resBorrowRight rfl (hreb s hs) hw', hl.trans hs, hB.mono hs,
            SubtypeTF.DescTgt_m186B.resBorrow.trans hdt, hout⟩
      | bot h0 h1 hf hc hwA =>
          subst h1
          exact ⟨Α, _, fun _ hs => hs, Finset.Subset.refl _, .refl, .refl,
            .inr (.inr (.inl ⟨_, rfl, h₀⟩))⟩
      | mutBorrowDeadRight h1 hd hf hpc hc =>
          subst h1
          exact ⟨Α, _, fun _ hs => hs, Finset.Subset.refl _, .refl, .refl,
            .inr (.inr (.inr (.inr ⟨.inl ⟨_, _, _, rfl, hd⟩, hf, hc⟩)))⟩
      | shrBorrowDeadRight h1 hd hf hc =>
          subst h1
          exact ⟨Α, _, fun _ hs => hs, Finset.Subset.refl _, .refl, .refl,
            .inr (.inr (.inr (.inr ⟨.inr ⟨_, _, rfl, hd⟩, hf, hc⟩)))⟩
      | _ => simp_all

/-- **The X1 congruence rebuild** (m515I's `x1Compose`, its core): at an X1 crossing, any current
    `c''` below the target's current at `filterLe a Α₁` gives a reservation view below the peeled
    target `t₁`. -/
theorem ResX1_m515I.cong {a β : Option Lifetime} {p c f : Ty} {Α₁ : LftSet} {t₁ : Ty}
    (hx : ResX1_m515I D Δ Γ a p c β f Α₁ t₁) :
    ∃ c' : Ty, SubtypeTF D Δ Γ (LftSet.filterLe Γ a Α₁) c c' ∧
      SubtypeTF.DescTgt_m186B D Δ t₁ c' ∧ c'.lifetimes ⊆ t₁.lifetimes ∧
      ∀ c'', SubtypeTF D Δ Γ (LftSet.filterLe Γ a Α₁) c'' c' →
        SubtypeTF D Δ Γ Α₁ (.resLoan (LftVar.ofOpt a) p c'' (LftVar.ofOpt β) f) t₁ := by
  obtain ⟨a', β', p', c', f', rfl, hge, hle, hp, hc, hf, hwp⟩ := hx
  refine ⟨c', hc, SubtypeTF.DescTgt_m186B.resCur_m515I, fun y hy => ?_, fun c'' hcc => ?_⟩
  · simp only [Ty.lifetimes, Finset.mem_union]
    exact .inl (.inl (.inr hy))
  · exact .resLoan (α := a) (α' := a') (β := β) (β' := β')
      (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
      hge hle hp hcc hf hwp

end BorrowCheck.BC


namespace BorrowCheck.LLBCA

/-! ### SPLIT-RES and the reservation's layer -/

/-- **SPLIT-RES** (m515I's `splitRes`): a loan spine with no activated node is an `SLPathFP` path,
    or an `SLPathFP` path `R₁` to a FIRST live reservation, its `.loan`, and a loan spine of the
    reservation's current. A field of a set of variants is an `SLPathFP` step when the set's
    actual constructor has an entry (`Value.SLPathFP.variants`), so the value's sets of variants
    are guarded (`Value.VariantsGuarded_m637`, well-formedness; round m639A). -/
theorem Value.LoanSpineAlong.splitRes_m515I : ∀ (P : PathElems) (v : Value),
    v.LoanSpineAlong false P → v.VariantsGuarded_m637 →
    (∃ P' : BC.PathElems, v.SLPathFP P P') ∨
    ∃ (R₁ R₂ : PathElems) (R₁' : BC.PathElems) (ℓ : LoanId) (a₀ : Lifetime) (a : Option Lifetime)
      (σ_p : BC.Ty) (w : Value) (vis : Bool) (b₀ : Lifetime) (b : Option Lifetime) (σ_f : BC.Ty)
      (σs : List BC.Ty),
      P = R₁ ++ .loan :: R₂ ∧ v.SLPathFP R₁ R₁' ∧
      Read v R₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs) ∧ w.LoanSpineAlong false R₂
  | [], _, _, _ => .inl ⟨[], .nil⟩
  | e :: P, v, hP, hg => by
      have lift : ∀ {c : Value},
          v.childAt e = some c → c.LoanSpineAlong false P →
          (∀ {Q Q'}, c.SLPathFP Q Q' → ∃ Q'', v.SLPathFP (e :: Q) Q'') →
          ((∃ P' : BC.PathElems, v.SLPathFP (e :: P) P') ∨
            ∃ (R₁ R₂ : PathElems) (R₁' : BC.PathElems) (ℓ : LoanId) (a₀ : Lifetime)
              (a : Option Lifetime) (σ_p : BC.Ty) (w : Value) (vis : Bool) (b₀ : Lifetime)
              (b : Option Lifetime) (σ_f : BC.Ty) (σs : List BC.Ty),
              e :: P = R₁ ++ .loan :: R₂ ∧ v.SLPathFP R₁ R₁' ∧
              Read v R₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs) ∧
              w.LoanSpineAlong false R₂) := by
        intro c hc hP' hup
        rcases splitRes_m515I P c hP'
            (fun Q T n τs vs V hr => hg (e :: Q) T n τs vs V (Read.cons_iff.mpr ⟨c, hc, hr⟩)) with ⟨P', hs⟩ | ⟨R₁, R₂, R₁', ℓ, a₀, a, σ_p, w, vis, b₀, b, σ_f,
            σs, rfl, hs, hr, hw⟩
        · obtain ⟨Q'', h⟩ := hup hs
          exact .inl ⟨Q'', h⟩
        · obtain ⟨Q'', h⟩ := hup hs
          exact .inr ⟨e :: R₁, R₂, Q'', ℓ, a₀, a, σ_p, w, vis, b₀, b, σ_f, σs, rfl, h,
            Read.cons_iff.mpr ⟨c, hc, hr⟩, hw⟩
      cases v with
      | box c =>
          cases e with
          | deref => exact lift (by simp [Value.childAt]) hP fun hs => ⟨_, .box hs⟩
          | _ => exact hP.elim
      | mutBorrow ℓ' a₀ a τp0 τp c =>
          cases e with
          | deref => exact lift (by simp [Value.childAt]) hP fun hs => ⟨_, .mutBorrow hs⟩
          | _ => exact hP.elim
      | fakeMutLoan a c =>
          cases e with
          | loan => exact lift (by simp [Value.childAt]) hP fun hs => ⟨_, .fakeMutLoan hs⟩
          | _ => exact hP.elim
      | shrLoan vis' ℓ' a c =>
          cases e with
          | loan =>
              cases vis' with
              | true => exact lift (by simp [Value.childAt]) hP fun hs => ⟨_, .shrLoanVis hs⟩
              | false => exact lift (by simp [Value.childAt]) hP fun hs => ⟨_, .shrLoanHid hs⟩
          | _ => exact hP.elim
      | resLoan res ℓ' a₀ a τp c vis' b₀ b τf τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  exact .inr ⟨[], P, [], ℓ', a₀, a, τp, c, vis', b₀, b, τf, τs, rfl, .nil,
                    .base rfl rfl, hP⟩
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | ifThenElse s b' c τi τ =>
          cases e with
          | ifThenElse =>
              cases b' with
              | true => exact lift (by simp [Value.childAt]) hP fun hs => ⟨_, .iteT hs⟩
              | false => exact lift (by simp [Value.childAt]) hP fun hs => ⟨_, .iteF hs⟩
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hP'⟩ := id hP
              exact lift (by simp [Value.childAt, hc]) hP' fun hs => ⟨_, .tuple hc hs⟩
          | _ => exact hP.elim
      | adt T n cn hdr τs vs ηs ζ φ =>
          cases cn with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hP'⟩ := id hP
                  exact lift (by simp [Value.childAt, hc]) hP' fun hs => ⟨_, .adt hc hs⟩
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | activatedResBorrow | activatedResLoan =>
          cases e with
          | loan => exact absurd hP.1 Bool.false_ne_true
          | _ => exact hP.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hP'⟩ := id hP
              exact lift (by simp [Value.childAt, hc]) hP' fun hs =>
                ⟨_, .variants (hg [] T n τs vs V (.base rfl rfl)) hc hs⟩
          | _ => exact hP.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
      | bot | fnPtr =>
          cases e with
          | _ => exact hP.elim

/-- A loan spine through `P' ++ S` is one through `P'` (round m518B; local copy of
    `Value.LoanSpineAlong.of_append_m295B`, `Cleanup/WalkReveal295.lean`). -/
theorem Value.LoanSpineAlong.prefix_m518B {act : Bool} :
    ∀ {P' S : PathElems} {v : Value}, v.LoanSpineAlong act (P' ++ S) → v.LoanSpineAlong act P'
  | [], _, _, _ => trivial
  | e :: P', S, v, h => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.LoanSpineAlong.prefix_m518B hP⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact h.elim
      | box w =>
          cases e with
          | deref => exact Value.LoanSpineAlong.prefix_m518B (v := w) h
          | var | field | loan | cycle | bot | ifThenElse => exact h.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref => exact Value.LoanSpineAlong.prefix_m518B (v := w) h
          | var | field | loan | cycle | bot | ifThenElse => exact h.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.LoanSpineAlong.prefix_m518B hP⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact h.elim
      | adt T n cons hd τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hP⟩ := h
                  exact ⟨w, hw, Value.LoanSpineAlong.prefix_m518B hP⟩
              | var | deref | loan | cycle | bot | ifThenElse => exact h.elim
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim
      | fakeMutLoan α w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.prefix_m518B (v := w) h
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | shrLoan vis ℓ α w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.prefix_m518B (v := w) h
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f ts =>
          cases res with
          | true =>
              cases e with
              | loan => exact Value.LoanSpineAlong.prefix_m518B (v := w) h
              | var | deref | field | cycle | bot | ifThenElse => exact h.elim
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim
      | ifThenElse s b w τ₀ τ =>
          cases e with
          | ifThenElse => exact Value.LoanSpineAlong.prefix_m518B (v := w) h
          | var | deref | field | loan | cycle | bot => exact h.elim
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan => exact ⟨h.1, Value.LoanSpineAlong.prefix_m518B (v := w) h.2⟩
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan => exact ⟨h.1, Value.LoanSpineAlong.prefix_m518B (v := w) h.2⟩
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
      | bot | fnPtr => simp [Value.LoanSpineAlong] at h

/-- The BC view of a live reservation. -/
theorem Value.toBC_resLoanTrue_m515I (ℓ : LoanId) (a₀ : Lifetime) (a : Option Lifetime)
    (σ_p : BC.Ty) (w : Value) (vis : Bool) (b₀ : Lifetime) (b : Option Lifetime) (σ_f : BC.Ty)
    (σs : List BC.Ty) :
    (Value.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs).toBC =
      .resLoan (BC.LftVar.ofOpt a) σ_p w.toBC (BC.LftVar.ofOpt b) (latestFuture σ_f σs) := by
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]

/-- A read through a live reservation's `.loan`. -/
theorem Read.throughRes_m515I {v N : Value} {R₁ X : PathElems} {ℓ : LoanId} {a₀ : Lifetime}
    {a : Option Lifetime} {σ_p : BC.Ty} {w : Value} {vis : Bool} {b₀ : Lifetime}
    {b : Option Lifetime} {σ_f : BC.Ty} {σs : List BC.Ty}
    (hru : Read v R₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs)) (hr : Read w X N) :
    Read v (R₁ ++ .loan :: X) N :=
  hru.append (Read.cons_iff.mpr ⟨w, rfl, hr⟩)

/-- A read through a live reservation's `.loan`, split. -/
theorem Read.splitRes_m515I {v N : Value} {R₁ X : PathElems} {ℓ : LoanId} {a₀ : Lifetime}
    {a : Option Lifetime} {σ_p : BC.Ty} {w : Value} {vis : Bool} {b₀ : Lifetime}
    {b : Option Lifetime} {σ_f : BC.Ty} {σs : List BC.Ty}
    (hru : Read v R₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs))
    (hr : Read v (R₁ ++ .loan :: X) N) : Read w X N := by
  obtain ⟨m, hm, hmr⟩ := hr.split
  cases Read.det hm hru
  obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  exact hcr

/-- **A write through a live reservation's `.loan`** is a write in its current, then the
    reservation with the new current written at `R₁`. -/
theorem Write.throughRes_m515I {v N' v' : Value} {R₁ X : PathElems} {ℓ : LoanId} {a₀ : Lifetime}
    {a : Option Lifetime} {σ_p : BC.Ty} {w : Value} {vis : Bool} {b₀ : Lifetime}
    {b : Option Lifetime} {σ_f : BC.Ty} {σs : List BC.Ty}
    (hru : Read v R₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs))
    (hw : Write v (R₁ ++ .loan :: X) N' v') :
    ∃ w', Write w X N' w' ∧ Write v R₁ (.resLoan true ℓ a₀ a σ_p w' vis b₀ b σ_f σs) v' := by
  obtain ⟨m, m', hm, hmw, hw₀⟩ := hw.split
  cases Read.det hm hru
  cases hmw with
  | resLoan hv hp ho hin =>
      cases hv
      cases hp
      subst ho
      exact ⟨_, hin, hw₀⟩
  | _ => simp_all

/-! ### RES-DESC: the composite outcome -/

/-- Proof-only (round m518B, RR1): **the outcome of the descent of `v.toBC ≤ τ` (index `Α`) along
    a loan spine `P` of `v`, through live reservations** — the end node `N` REACHED (`N.toBC ≤ t`),
    a NODE JUDGEMENT (`BC.SubtypeTF.ArlPreJ`: Subtype-Bot, RightForget at a live region,
    Dead-Right) at a node of a prefix (a crossed reservation included), or X2 at a crossed
    reservation (Subtype-ReservedLoan-Left's data, `BC.ResX2_m515I`). In each, the target node `t`
    is a target node of `τ` (`DescTgt`), names only lifetimes of `τ`, its index is bounded by `Α`
    and `τ` (`BC.LftSet.ArlBound`), and any node below `t` written at the node's position
    re-checks `v` (the rebuild, by `Write`: through a crossed X1 reservation it is the
    Subtype-ReservedLoan congruence). -/
def Value.ResDescOut_m515I (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (v : Value) (τ : BC.Ty) (P : PathElems) : Prop :=
  (∃ (N : Value) (t : BC.Ty) (Α' : BC.LftSet), Read v P N ∧ BC.SubtypeTF D Δ Γ Α' N.toBC t ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧ t.lifetimes ⊆ τ.lifetimes ∧
    BC.LftSet.ArlBound Γ Α τ Α' ∧
    ∀ N' v', Write v P N' v' → BC.SubtypeTF D Δ Γ Α' N'.toBC t → BC.SubtypeTF D Δ Γ Α v'.toBC τ) ∨
  (∃ (P₁ P₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet), P = P₁ ++ P₂ ∧
    Read v P₁ N ∧ BC.SubtypeTF.ArlPreJ D Δ Γ Α' N.toBC t ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧ t.lifetimes ⊆ τ.lifetimes ∧
    BC.LftSet.ArlBound Γ Α τ Α' ∧
    ∀ N' v', Write v P₁ N' v' → BC.SubtypeTF D Δ Γ Α' N'.toBC t →
      BC.SubtypeTF D Δ Γ Α v'.toBC τ) ∨
  (∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (a₀ : Lifetime) (a : Option Lifetime) (σ_p : BC.Ty)
      (w : Value) (vis : Bool) (b₀ : Lifetime) (b : Option Lifetime) (σ_f : BC.Ty)
      (σs : List BC.Ty) (t : BC.Ty) (Α' : BC.LftSet),
    P = P₁ ++ .loan :: P₂ ∧ Read v P₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs) ∧
    BC.ResX2_m515I D Δ Γ a σ_p w.toBC b (latestFuture σ_f σs) Α' t ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧ t.lifetimes ⊆ τ.lifetimes ∧
    BC.LftSet.ArlBound Γ Α τ Α' ∧
    ∀ N' v', Write v P₁ N' v' → BC.SubtypeTF D Δ Γ Α' N'.toBC t →
      BC.SubtypeTF D Δ Γ Α v'.toBC τ)

section ResDesc

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- **The `SLPathFP` layer** (DESC-TRACK, its outcome restated by `Write`): along an `SLPathFP`
    path `P` reading `u`, the descent reaches `u` (with the rebuild at `P`) or judges a node at a
    prefix. -/
theorem Value.SLPathFP.descLayer_m515I {v u : Value} {P : PathElems} {P' : BC.PathElems}
    {Α : BC.LftSet} {τ : BC.Ty} (hD : D.WellFormed) (hs : v.SLPathFP P P') (hru : Read v P u)
    (hwf : v.toBC.WellFormed D Δ) (h : BC.SubtypeTF D Δ Γ Α v.toBC τ) :
    (∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ Γ Α' u.toBC t ∧
      BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧ t.lifetimes ⊆ τ.lifetimes ∧
      BC.LftSet.ArlBound Γ Α τ Α' ∧
      ∀ N' v', Write v P N' v' → BC.SubtypeTF D Δ Γ Α' N'.toBC t →
        BC.SubtypeTF D Δ Γ Α v'.toBC τ) ∨
    (∃ (P₁ P₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet), P = P₁ ++ P₂ ∧
      Read v P₁ N ∧ BC.SubtypeTF.ArlPreJ D Δ Γ Α' N.toBC t ∧
      BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧ t.lifetimes ⊆ τ.lifetimes ∧
      BC.LftSet.ArlBound Γ Α τ Α' ∧
      ∀ N' v', Write v P₁ N' v' → BC.SubtypeTF D Δ Γ Α' N'.toBC t →
        BC.SubtypeTF D Δ Γ Α v'.toBC τ) := by
  rcases BC.SubtypeTF.fieldDescTr_m457I hD _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _)
      (hs.read_toBC hru) hwf h with ⟨t, Α', hst, htg, hT, hB, -, hr⟩ |
    ⟨P₁', P₂', u₁, t, Α', hP, hst, hj, htg, hT, hB, -, hr⟩
  · exact .inl ⟨t, Α', hst, htg, hT.lifetimes_subset, hB,
      fun N' v' hw hN' => hr N'.toBC v'.toBC (hs.write_toBC hru hw) hN'⟩
  · obtain ⟨R₁, R₂, rfl, hs₁, -⟩ := hs.split_fwv hP hst
    obtain ⟨N, hrN, -⟩ := hru.split
    have hNu : N.toBC = u₁ := BC.Ty.LoanAtFP.det_fwv (hs₁.read_toBC hrN) hst
    subst hNu
    exact .inr ⟨R₁, R₂, N, t, Α', rfl, hrN, hj, htg, hT.lifetimes_subset, hB,
      fun N' v' hw hN' => hr N'.toBC v'.toBC (hs₁.write_toBC hrN hw) hN'⟩

/-- **RES-DESC** (round m518B, RR1): the descent of `v.toBC ≤ τ` along ANY loan spine `P` with no
    activated node reading `M`, through any number of live reservations (strong induction on the
    path's length: `Value.LoanSpineAlong.splitRes_m515I`, DESC-TRACK on the `SLPathFP` layer,
    RES-HEAD at the crossed reservation, the recursion into its current at `filterLe a Α₁` against
    the X1 target's current, composed by `BC.ResX1_m515I.cong`). The value's sets of variants are
    guarded (`Value.VariantsGuarded_m637`, SPLIT-RES's hypothesis; round m639A). -/
theorem Value.resDesc_m515I (hD : D.WellFormed) :
    ∀ (n : Nat) (P : PathElems), P.length < n → ∀ (v M : Value) (Α : BC.LftSet) (τ : BC.Ty),
      v.LoanSpineAlong false P → v.VariantsGuarded_m637 → Read v P M → v.toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ Α v.toBC τ → Value.ResDescOut_m515I D Δ Γ Α v τ P := by
  intro n
  induction n with
  | zero => intro P hP; exact absurd hP (Nat.not_lt_zero _)
  | succ n ih =>
  intro P hPn v M Α τ hls hg hrM hwf h
  rcases Value.LoanSpineAlong.splitRes_m515I P v hls hg with ⟨P', hs⟩ | ⟨R₁, R₂, R₁', ℓ, a₀, a, σ_p, w, vis, b₀, b,
      σ_f, σs, rfl, hs₁, hru, hlw⟩
  · rcases hs.descLayer_m515I hD hrM hwf h with ⟨t, Α', hst, htg, hT, hB, hr⟩ |
      ⟨P₁, P₂, N, t, Α', hP, hrN, hj, htg, hT, hB, hr⟩
    · exact .inl ⟨M, t, Α', hrM, hst, htg, hT, hB, hr⟩
    · exact .inr (.inl ⟨P₁, P₂, N, t, Α', hP, hrN, hj, htg, hT, hB, hr⟩)
  · rcases hs₁.descLayer_m515I hD hru hwf h with ⟨t, Α', hst, htg, hT, hB, hr⟩ |
      ⟨P₁, P₂, N, t, Α', hP, hrN, hj, htg, hT, hB, hr⟩
    · rw [Value.toBC_resLoanTrue_m515I] at hst
      have hwu : (BC.Ty.resLoan (BC.LftVar.ofOpt a) σ_p w.toBC (BC.LftVar.ofOpt b)
          (latestFuture σ_f σs)).WellFormed D Δ := by
        rw [← Value.toBC_resLoanTrue_m515I ℓ a₀ a σ_p w vis b₀ b σ_f σs]
        exact (hs₁.read_toBC hru).wellFormed hwf
      obtain ⟨-, -, hwp, hwc, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwu
      obtain ⟨Α₁, t₁, hpeel, hl₁, hB₁, hdt₁, hout⟩ :=
        BC.SubtypeTF.resHeadTr_m515I hwp _ Α' t (Nat.lt_succ_self _) hst
      /- the rebuild at the reservation's position, through the peels -/
      have hreb₁ : ∀ N' v', Write v R₁ N' v' → BC.SubtypeTF D Δ Γ Α₁ N'.toBC t₁ →
          BC.SubtypeTF D Δ Γ Α v'.toBC τ := fun N' v' hw hN' => hr N' v' hw (hpeel _ hN')
      have hτ₁ : t₁.lifetimes ⊆ τ.lifetimes := hl₁.trans hT
      have hB₁' : BC.LftSet.ArlBound Γ Α τ Α₁ := BC.LftSet.ArlBound.trans hB hB₁ hT
      have htg₁ : BC.SubtypeTF.DescTgt_m186B D Δ τ t₁ := htg.trans hdt₁
      rcases hout with hx1 | hx2 | hj₁
      · /- X1: the reservation is transparent, recurse into its current -/
        obtain ⟨c', hc, hdc', hlc', hcong⟩ := hx1.cong
        have hc'τ : c'.lifetimes ⊆ τ.lifetimes := hlc'.trans hτ₁
        have hBa : BC.LftSet.ArlBound Γ Α τ (BC.LftSet.filterLe Γ a Α₁) :=
          BC.LftSet.ArlBound.trans hB₁' BC.LftSet.ArlBound.filterLe_m457I hτ₁
        have htgc : BC.SubtypeTF.DescTgt_m186B D Δ τ c' := htg₁.trans hdc'
        have hlift : ∀ (X : PathElems) {Α₂ : BC.LftSet} {t₂ : BC.Ty},
            (∀ N' w', Write w X N' w' → BC.SubtypeTF D Δ Γ Α₂ N'.toBC t₂ →
              BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ a Α₁) w'.toBC c') →
            ∀ N' v', Write v (R₁ ++ .loan :: X) N' v' → BC.SubtypeTF D Δ Γ Α₂ N'.toBC t₂ →
              BC.SubtypeTF D Δ Γ Α v'.toBC τ := by
          intro X Α₂ t₂ hin N' v' hw hN'
          obtain ⟨w', hw₁, hw₀⟩ := Write.throughRes_m515I hru hw
          refine hreb₁ _ v' hw₀ ?_
          rw [Value.toBC_resLoanTrue_m515I]
          exact hcong _ (hin N' w' hw₁ hN')
        have hrw : Read w R₂ M := Read.splitRes_m515I hru hrM
        have hlt : R₂.length < n := by
          simp only [List.length_append, List.length_cons] at hPn
          omega
        have hgw : w.VariantsGuarded_m637 := fun Q T n τs vs V hr =>
          hg (R₁ ++ .loan :: Q) T n τs vs V (Read.throughRes_m515I hru hr)
        rcases ih R₂ hlt w M _ c' hlw hgw hrw hwc hc with
          ⟨N, t₂, Α₂, hrN, hs₂, htg₂, hT₂, hB₂, hr₂⟩ |
          ⟨P₁, P₂, N, t₂, Α₂, rfl, hrN, hj₂, htg₂, hT₂, hB₂, hr₂⟩ |
          ⟨P₁, P₂, ℓ', a₀', a', σ_p', w₂, vis', b₀', b', σ_f', σs', t₂, Α₂, rfl, hrN, hx₂, htg₂,
            hT₂, hB₂, hr₂⟩
        · exact .inl ⟨N, t₂, Α₂, Read.throughRes_m515I hru hrN, hs₂, htgc.trans htg₂,
            hT₂.trans hc'τ, BC.LftSet.ArlBound.trans hBa hB₂ hc'τ, hlift R₂ hr₂⟩
        · refine .inr (.inl ⟨R₁ ++ .loan :: P₁, P₂, N, t₂, Α₂, by simp,
            Read.throughRes_m515I hru hrN, hj₂, htgc.trans htg₂, hT₂.trans hc'τ,
            BC.LftSet.ArlBound.trans hBa hB₂ hc'τ, hlift P₁ hr₂⟩)
        · refine .inr (.inr ⟨R₁ ++ .loan :: P₁, P₂, ℓ', a₀', a', σ_p', w₂, vis', b₀', b', σ_f',
            σs', t₂, Α₂, by simp, Read.throughRes_m515I hru hrN, hx₂, htgc.trans htg₂,
            hT₂.trans hc'τ, BC.LftSet.ArlBound.trans hBa hB₂ hc'τ, hlift P₁ hr₂⟩)
      · /- X2 at the reservation -/
        exact .inr (.inr ⟨R₁, R₂, ℓ, a₀, a, σ_p, w, vis, b₀, b, σ_f, σs, t₁, Α₁, rfl, hru, hx2,
          htg₁, hτ₁, hB₁', hreb₁⟩)
      · /- a node judgement at the reservation -/
        refine .inr (.inl ⟨R₁, .loan :: R₂, _, t₁, Α₁, rfl, hru, ?_, htg₁, hτ₁, hB₁', hreb₁⟩)
        rw [Value.toBC_resLoanTrue_m515I]
        exact hj₁
    · /- a node judgement above the reservation -/
      exact .inr (.inl ⟨P₁, P₂ ++ .loan :: R₂, N, t, Α', by rw [hP, List.append_assoc], hrN, hj,
        htg, hT, hB, hr⟩)

end ResDesc

/-- **RES-DESC at a folded field** (round m518B; `Value.fieldDescTr_of_wf_m457I` through
    reservations): the field `k` of a well-formed folded value, its typing against the
    instantiated field type descended along any loan spine of the field. -/
theorem Value.resDesc_of_wf_m515I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} {R : PathElems} {M : Value} (hD : D.WellFormed)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γh Α ad)
    (hk : k < vs.length) (hls : vs[k].LoanSpineAlong false R) (hrM : Read vs[k] R M) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      Value.ResDescOut_m515I D Δ.toBC Γh Α vs[k]
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R := by
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  exact ⟨T_d, hT, hk', Value.resDesc_m515I hD _ R (Nat.lt_succ_self _) vs[k] M Α _ hls
    hwfk.variantsGuarded_m638 hrM hfwf
    ((hty trivial k hk hk').toTransFree hD hfwf)⟩

/-! ### HID-BELOW-VIEW on the composite's reached outcome; VIS-NO-HBV's core for it -/

/-- Proof-only (round m518B): **HID-BELOW-VIEW at the reached end of RES-DESC** —
    `Env.HidBelowViewTr_m457I` with the composite's tracking (the target's lifetimes among the field
    type's, in place of the `TgtAlong_m457I` path, which has no reserved-loan step) and the
    `Write`-based rebuild along the loan spine `P` of `v`. -/
def Env.HidBelowViewR_m515I (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γh : BC.LftCtx)
    (Hd : Lifetime → Prop) (Α : BC.LftSet) (v : Value) (τ : BC.Ty) (P : PathElems) (u : BC.Ty)
    (a : Lifetime) : Prop :=
  ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Α' : BC.LftSet),
    BC.SubtypeTF D Δ Γh Α' u (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ (.mutBorrow β τ'_p τ'_c) ∧
    (BC.Ty.mutBorrow β τ'_p τ'_c).lifetimes ⊆ τ.lifetimes ∧ BC.LftSet.ArlBound Γh Α τ Α' ∧
    (∀ N' v', Write v P N' v' → BC.SubtypeTF D Δ Γh Α' N'.toBC (.mutBorrow β τ'_p τ'_c) →
      BC.SubtypeTF D Δ Γh Α v'.toBC τ) ∧
    ∃ γ, Hd γ ∧ BC.LftLe Γh (some γ) (some a) ∧ (β = some γ ∨ ∃ b ∈ Α', BC.LftLe Γh (some γ) b)

/-- **VIS-NO-HBV's core for the composite** (`Env.visNoHbv_core_m457I`, which reads only the
    target's lifetimes and the index bound). -/
theorem Env.visNoHbvR_core_m515I {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} {Α : BC.LftSet} {v : Value} {τ : BC.Ty} {P : PathElems} {u : BC.Ty}
    {a : Lifetime}
    (hA : ∀ μ ∈ Α, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) → ¬ BC.LftLe Γh (some γ) μ)
    (hτ : ∀ l ∈ τ.lifetimes, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) →
      ¬ BC.LftLe Γh (some γ) (some l))
    (hnone : ∀ γ, Hd γ → ¬ BC.LftLe Γh (some γ) none) :
    ¬ Env.HidBelowViewR_m515I D Δ Γh Hd Α v τ P u a := by
  rintro ⟨β, p, c, Β, -, -, hT, hB, -, γ, hγ, hγa, hβ | ⟨b, hb, hγb⟩⟩
  · subst hβ
    have hmem : γ ∈ (BC.Ty.mutBorrow (some γ : Option Lifetime) p c).lifetimes := by
      simp [BC.Ty.lifetimes]
    exact hτ γ (hT hmem) γ hγ hγa .refl
  · obtain ⟨δ, hbδ, hδ⟩ := hB b hb
    have hγδ := BC.LftLe.trans hγb hbδ
    rcases hδ with hδ | hδ
    · exact hA δ hδ γ hγ hγa hγδ
    · cases δ with
      | none => exact hnone γ hγ hγδ
      | some z => exact hτ z (hδ z rfl) γ hγ hγa hγδ


/-- **VIS-NO-HBV at a VISIBLE fold, on the composite** (round m518B; `Env.visNoHbv_fold_m457I`'s
    twin: the same three clauses fed to `Env.visNoHbvR_core_m515I`). -/
theorem Env.visNoHbvR_fold_m518B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {x : String} {root : Value}
    (hbind : (BC.Binder.named x, root) ∈ Ω.bindings) {Q : PathElems} (hvis : root.VisibleAlong Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) {T_d : BC.TypeDecl}
    {k : Nat} {τ : BC.Ty} (hf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ)
    {a : Lifetime}
    (hηs : ∀ η ∈ ηs, ∀ γ ∈ Ω.hidden, BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) →
      ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) (some η))
    {v : Value} {P : PathElems} {u : BC.Ty} :
    ¬ Env.HidBelowViewR_m515I D Δ (Env.hctx Γ Ω) (· ∈ Ω.hidden)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v τ P u a := by
  have hnone : ∀ γ, γ ∈ Ω.hidden → ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) none := fun γ hγ hle =>
    BC.LftLiveOpt.not_le_none (by
      show γ ∈ (Env.hctx Γ Ω).live
      exact (Env.hctx_live_mem_iff Γ Ω γ).mpr (.inr hγ)) hle
  have hnh : ∀ y ∈ root.toBC.lifetimes, y ∉ Ω.hidden := fun y hy hh => by
    have h' : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, hy⟩
    rw [hhw.2.2.1 x root hbind] at h'
    simp at h'
  have hA : ∀ μ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q, ∀ γ, γ ∈ Ω.hidden →
      BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) → ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) μ := by
    refine Value.alphaAt_good_visible_m420A
      (G := fun μ => ∀ γ, γ ∈ Ω.hidden → BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) →
        ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) μ)
      (fun x b hxb hb γ hγ hγa hγx => hb γ hγ hγa (hγx.trans hxb))
      (fun γ hγ _ hle => hnone γ hγ hle) Q hvis
      (fun y hy γ hγ _ hle => Env.hidLe_notHidden_m420A hhw hγ (hnh y hy) hle)
      (fun μ hμ => absurd hμ (Finset.notMem_empty μ))
  have hKl : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ⊆ root.toBC.lifetimes := by
    have := Value.toBC_lifetimes_visibleAlong_m457I Q hvis hrK
    rwa [Value.toBC_adt_folded_m460A] at this
  refine Env.visNoHbvR_core_m515I hA (fun l hl γ hγ hγa hle => ?_) hnone
  rcases Finset.mem_union.mp (FoldExLink.fieldTypesExists_lifetimes_subset (T := T) hf hl) with
    hl | hl
  · exact Env.hidLe_notHidden_m420A hhw hγ (hnh l (hKl hl)) hle
  · exact hηs l (List.mem_toFinset.mp hl) γ hγ hγa hle

/-- **VIS-NO-HBV at the exit residue's visible fold, on the composite** (round m518B;
    `Env.visNoHbv_m457I`'s twin). -/
theorem Env.visNoHbvR_m518B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) {P Q S : PathElems} {e : PathElem}
    (hP : P = Q ++ e :: S) {α₀ a : Lifetime}
    (hpin : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P)
    (haα₀ : BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀)) (hvis : root.VisibleAlong Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) {T_d : BC.TypeDecl}
    {k : Nat} {τ : BC.Ty} (hf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ)
    {v : Value} {P' : PathElems} {u : BC.Ty} :
    ¬ Env.HidBelowViewR_m515I D Δ (Env.hctx Γ Ω) (· ∈ Ω.hidden)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v τ P' u a :=
  Env.visNoHbvR_fold_m518B hhw (List.mem_of_getElem? hget) hvis hrK hf
    (Env.existential_noHbv_m457I hhw haα₀ hget hpin hP hrK)

end BorrowCheck.LLBCA

