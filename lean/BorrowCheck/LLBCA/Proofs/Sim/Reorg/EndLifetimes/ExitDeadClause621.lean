module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitHideNorm599
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormEndable348
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DrFold585
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapOpen

/-!
# The image's dead clause at the End exit (round m621B, DC-E of `reports/bc3-wI-m618.md`)

`reports/bc3-wB-m621.md`. At a root whose BC view is endable in `Γ` (every root named in `E`,
`Env.ExitEndable`), the BC view is dead-good in `Γ^Ω` (`BC.Ty.Endable.deadGood_m256A`), and
dead-goodness goes down every pin path (`Value.deadGood_pinAlong_m256A`): into the stored type of
every activated node (`Env.actStored_deadGood_m621B`, m618I's T3) and into the field instance of
every fold (`Env.foldField_deadGood_m621B`, m348A's argument). A NORM of the violator `M` (view
`∅`, the dead region) whose written content re-checks against such a dead-good type gives `M`'s
FULL form — along ANY loan spine with no activated node, live reservations `RL(true)` included
(`DC621.normFull_deadGood`, through m585's `Value.SLPathRX_m585` and the BC paths
`BC.Ty.AtX_m571A` / `BC.Ty.ReplX_m571A`, which `BC.Ty.GPath_m256A` follows into a reserved loan's
current, `resLoanCur`). Hence:

* `Env.actNormFullLS_endable_m621B` (m618I's T7 extended to loan spines): ActNORM's data at an
  endable root gives `M`'s full form — the (L1) leftover of `Env.ChainLeftLSA_m477A` (C5) and
  `Env.ActOtherOpen.rest`'s (N″) (C1) are refuted at endable roots;
* `Env.normFullFormLS_endable_m621B` (`Env.normFullForm_endable_m348A` extended from `SLPathFP` to
  loan spines) and `Env.normReadyFull_endable_m621B`: a NORM-ready decomposition of the violator's
  path at an endable root gives its full form — the (LN) leftover of `Env.ExitResLeftN_m561A` is
  refuted at endable roots.

BC helpers (proof-side): `BC.Ty.AtX_m571A.gpath_m621B`, `.wf_m621B`; `BC.Ty.ReplX_m571A.readNew_m621B`,
`.wf_m621B`; compatibility of reserved heads with one component replaced.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- An extended path through loans (`Ty.AtX_m571A`) is a transparent path of `Ty.GPath_m256A`
    (reserved-borrow current through the borrow form, reserved-loan future through the loan form,
    reserved-loan current by `resLoanCur`). -/
theorem Ty.AtX_m571A.gpath_m621B {D : DeclCtx} {ok : Option Lifetime → Prop} :
    ∀ {τ : Ty} {P : PathElems} {u : Ty}, Ty.AtX_m571A τ P u →
      ∃ P', Ty.GPath_m256A D ok τ P' u := by
  intro τ P u h
  induction h with
  | nil => exact ⟨[], .nil⟩
  | box _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .box h'⟩
  | tuple hg _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .tuple hg h'⟩
  | cons hg _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .cons hg h'⟩
  | mutBorrow _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .mutBorrow h'⟩
  | mutLoan _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .mutLoan h'⟩
  | shrLoan _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .shrLoan h'⟩
  | ite0 _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .ite0 h'⟩
  | ite1 _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .ite1 h'⟩
  | resCur _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .resBorrow (.mutBorrow h')⟩
  | resFut _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .resLoan (.mutLoan h')⟩
  | resCurL _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .resLoanCur h'⟩
  | variants hl hk _ ih =>
      obtain ⟨P', h'⟩ := ih
      exact ⟨_, .variants hl hk h'⟩

/-- Well-formedness descends along an extended path through loans. -/
theorem Ty.AtX_m571A.wf_m621B {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {u R m}, Ty.AtX_m571A u R m → u.WellFormed D Δ → m.WellFormed D Δ := by
  intro u R m h
  induction h with
  | nil => exact id
  | box _ ih => exact fun hw => ih (Ty.WellFormed.box_iff.mp hw)
  | tuple hget _ ih =>
      exact fun hw => ih (Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact fun hw => ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact fun hw => ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | mutLoan _ ih => exact fun hw => ih (Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan _ ih => exact fun hw => ih (Ty.WellFormed.shrLoan_iff.mp hw).1
  | ite0 _ ih => exact fun hw => ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.1
  | ite1 _ ih => exact fun hw => ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.2
  | resCur _ ih => exact fun hw => ih (Ty.WellFormed.resBorrow_iff.mp hw).2.1
  | resFut _ ih => exact fun hw => ih (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
  | resCurL _ ih => exact fun hw => ih (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1
  | variants hl hk _ ih =>
      exact fun hw => by
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
        exact ih ((Ty.WellFormed.variants_inv hw).2 _ _ hl _ hk')

/-- The replacing node is read at the path of an extended replacement. -/
theorem Ty.ReplX_m571A.readNew_m621B : ∀ {σ : Ty} {P : PathElems} {u w σ' : Ty},
    Ty.ReplX_m571A σ P u w σ' → Ty.AtX_m571A σ' P w := by
  intro σ P u w σ' h
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hg _ ih =>
      exact .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1) ih
  | cons hg _ ih =>
      exact .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1) ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | resCur _ ih => exact .resCur ih
  | resFut _ ih => exact .resFut ih
  | resCurL _ ih => exact .resCurL ih
  | variants hl hg _ ih =>
      exact .variants (Variants.lookup_set_self (Variants.lt_length_of_lookup hl))
        (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1) ih

/-- Compatibility of two reserved-borrow types differing in their current. -/
theorem Compat.resBorrowCurV_m621B {D : DeclCtx} {α β : Option LftVar} {τ_p τ'_p τ_f : Ty}
    (hα : LftVar.ClosedIn [] α) (hβ : LftVar.ClosedIn [] β) (h : Compat D τ_p τ'_p) :
    Compat D (.resBorrow α τ_p β τ_f) (.resBorrow α τ'_p β τ_f) := by
  rw [LftVar.eq_ofOpt_m256A hα, LftVar.eq_ofOpt_m256A hβ]
  refine .resBorrow (α := LftVar.toFree? α) (β := LftVar.toFree? β)
    (by rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt]) ?_
  refine .symm (.resBorrow (α := LftVar.toFree? α) (β := LftVar.toFree? β)
    (by rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt]) ?_)
  exact .mutBorrow rfl rfl .refl h.symm

/-- Compatibility of two reserved-loan types differing in their future. -/
theorem Compat.resLoanFutV_m621B {D : DeclCtx} {α β : Option LftVar} {τ_p τ_c τ_f τ'_f : Ty}
    (hα : LftVar.ClosedIn [] α) (hβ : LftVar.ClosedIn [] β) (hpc : Compat D τ_p τ_c)
    (hcf : Compat D τ_c τ_f) (hcf' : Compat D τ_c τ'_f) :
    Compat D (.resLoan α τ_p τ_c β τ_f) (.resLoan α τ_p τ_c β τ'_f) := by
  rw [LftVar.eq_ofOpt_m256A hα, LftVar.eq_ofOpt_m256A hβ]
  refine .resLoan (α := LftVar.toFree? α) (β := LftVar.toFree? β)
    (by rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt]) hpc hcf ?_
  exact .symm (.resLoan (α := LftVar.toFree? α) (β := LftVar.toFree? β)
    (by rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt]) hpc hcf' .refl)

/-- Compatibility of two reserved-loan types differing in their current. -/
theorem Compat.resLoanCurV_m621B {D : DeclCtx} {α β : Option LftVar} {τ_p τ_c τ'_c τ_f : Ty}
    (hα : LftVar.ClosedIn [] α) (hβ : LftVar.ClosedIn [] β) (hpc : Compat D τ_p τ_c)
    (hcf : Compat D τ_c τ_f) (h : Compat D τ_c τ'_c) :
    Compat D (.resLoan α τ_p τ_c β τ_f) (.resLoan α τ_p τ'_c β τ_f) := by
  rw [LftVar.eq_ofOpt_m256A hα, LftVar.eq_ofOpt_m256A hβ]
  refine .resLoan (α := LftVar.toFree? α) (β := LftVar.toFree? β)
    (by rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt]) hpc hcf ?_
  exact h.trans (.symm (.resLoan (α := LftVar.toFree? α) (β := LftVar.toFree? β)
    (by rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt]) (hpc.trans h)
    (h.symm.trans hcf) .refl))

/-- **An extended replacement by a compatible well-formed node keeps well-formedness, and the
    result is compatible with the source** (`Ty.LoanReplaceFP.wf_m348A` with the reserved steps). -/
theorem Ty.ReplX_m571A.wf_m621B {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ : Ty} {P : PathElems} {u w σ' : Ty}, Ty.ReplX_m571A σ P u w σ' →
      σ.WellFormed D Δ → w.WellFormed D Δ → Compat D u w →
      σ'.WellFormed D Δ ∧ Compat D σ σ' := by
  intro σ P u w σ' h
  induction h with
  | nil => exact fun _ hw hc => ⟨hw, hc⟩
  | box _ ih =>
      intro hσ hw hc
      obtain ⟨h1, h2⟩ := ih (Ty.WellFormed.box_iff.mp hσ) hw hc
      exact ⟨Ty.WellFormed.box_iff.mpr h1, .box rfl rfl h2⟩
  | @tuple τs i τ τ' u w P hg _ ih =>
      intro hσ hw hc
      have hall := Ty.WellFormed.tuple_iff.mp hσ
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      obtain ⟨h1, h2⟩ := ih (hall _ (List.getElem_mem hi)) hw hc
      refine ⟨Ty.WellFormed.tuple_iff.mpr fun x hx => ?_,
        .tuple rfl rfl (by simp) fun j hj => ?_⟩
      · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hall x hx
        · exact h1
      · by_cases hji : i = j
        · subst hji
          simpa using h2
        · rw [List.getElem_set_ne hji]
          exact .refl
  | @cons T n τs υs k υ υ' u w P hg _ ih =>
      intro hσ hw hc
      obtain ⟨hτs, ⟨T_d, hT, harity, hn, hlenf, hlayout⟩, hυs⟩ := Ty.WellFormed.cons_iff.mp hσ
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      obtain ⟨h1, h2⟩ := ih (hυs _ (List.getElem_mem hk)) hw hc
      have hlen' : (υs.set k υ').length = υs.length := List.length_set ..
      have hlay' : ∀ j (hj : j < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length)
          (hj' : j < (υs.set k υ').length),
          Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[j]
            (υs.set k υ')[j] := by
        intro j hj hj'
        by_cases hkj : k = j
        · subst hkj
          simpa using (hlayout k hj hk).trans h2
        · rw [List.getElem_set_ne hkj]
          exact hlayout j hj (by simpa using hj')
      refine ⟨Ty.WellFormed.cons_iff.mpr ⟨hτs, ⟨T_d, hT, harity, hn, by rw [hlen']; exact hlenf,
        hlay'⟩, fun x hx => ?_⟩, ?_⟩
      · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hυs x hx
        · exact h1
      · apply Compat.trans (τ'' := .adt T
          ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map LftVar.ofOpt) τs)
        · exact .consAdtOld rfl rfl hT (by simp) rfl (fun _ _ => .refl) hn rfl hlenf.symm
            (fun j hj => (hlayout j (by omega) hj).symm) harity.symm
        · apply Compat.symm
          exact .consAdtOld rfl rfl hT (by simp) rfl (fun _ _ => .refl) hn rfl
            (by rw [hlen']; exact hlenf.symm)
            (fun j hj => (hlay' j (by rw [hlen'] at hj; omega) hj).symm) harity.symm
  | mutBorrow _ ih =>
      intro hσ hw hc
      obtain ⟨hpc, hp, hcw, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hcw hw hc
      exact ⟨Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc.trans h2, hp, h1, hcl⟩,
        Compat.mutBorrowV_m348A hcl hcl .refl h2⟩
  | mutLoan _ ih =>
      intro hσ hw hc
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hτ hw hc
      exact ⟨Ty.WellFormed.mutLoan_iff.mpr ⟨h1, hcl⟩, Compat.mutLoanV_m348A hcl h2⟩
  | shrLoan _ ih =>
      intro hσ hw hc
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hτ hw hc
      exact ⟨Ty.WellFormed.shrLoan_iff.mpr ⟨h1, hcl⟩, Compat.shrLoanV_m348A hcl h2⟩
  | @ite0 s τ₀ τ₀' τ₁ _ _ _ _ ih =>
      intro hσ hw hc
      obtain ⟨h01, h0, hw1⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih h0 hw hc
      have hX : Compat D (.ifThenElse s τ₀' τ₁) τ₀ := .ifThenElse rfl h2.symm h01.symm
      exact ⟨Ty.WellFormed.ifThenElse_iff.mpr ⟨h2.symm.trans h01, h1, hw1⟩,
        .ifThenElse rfl hX.symm (h01.symm.trans hX.symm)⟩
  | @ite1 s τ₀ τ₁ τ₁' _ _ _ _ ih =>
      intro hσ hw hc
      obtain ⟨h01, hw0, h0⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih h0 hw hc
      have hX : Compat D (.ifThenElse s τ₀ τ₁') τ₁ := .ifThenElse rfl h01 h2.symm
      exact ⟨Ty.WellFormed.ifThenElse_iff.mpr ⟨h01.trans h2, hw0, h1⟩,
        .ifThenElse rfl (h01.trans hX.symm) hX.symm⟩
  | resCur _ ih =>
      intro hσ hw hc
      obtain ⟨hpf, hp, hf, hα, hβ⟩ := Ty.WellFormed.resBorrow_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hp hw hc
      exact ⟨Ty.WellFormed.resBorrow_iff.mpr ⟨h2.symm.trans hpf, h1, hf, hα, hβ⟩,
        Compat.resBorrowCurV_m621B hα hβ h2⟩
  | resFut _ ih =>
      intro hσ hw hc
      obtain ⟨hpc, hpf, hp, hcw, hf, hα, hβ⟩ := Ty.WellFormed.resLoan_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hf hw hc
      exact ⟨Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpf.trans h2, hp, hcw, h1, hα, hβ⟩,
        Compat.resLoanFutV_m621B hα hβ hpc (hpc.symm.trans hpf) ((hpc.symm.trans hpf).trans h2)⟩
  | resCurL _ ih =>
      intro hσ hw hc
      obtain ⟨hpc, hpf, hp, hcw, hf, hα, hβ⟩ := Ty.WellFormed.resLoan_iff.mp hσ
      obtain ⟨h1, h2⟩ := ih hcw hw hc
      exact ⟨Ty.WellFormed.resLoan_iff.mpr ⟨hpc.trans h2, hpf, hp, h1, hf, hα, hβ⟩,
        Compat.resLoanCurV_m621B hα hβ hpc (hpc.symm.trans hpf) h2⟩
  | variants hl hget _ ih =>
      intro hσ hw hc
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨h1, h2⟩ := ih ((Ty.WellFormed.variants_inv hσ).2 _ _ hl _ hk) hw hc
      exact Ty.LoanReplaceFP.wf_m348A (.variants hl hget .nil) hσ h1 h2

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- **The NORM core with a dead-good target** (round m621B): `M` read along a loan spine `S` with no
    activated node of `c` (live reservations allowed), the content with `M` normed (view `∅`)
    re-checking against a dead-good type `τ` at any index: `M`'s FULL form. The written content's
    BC view is an extended replacement (`Value.SLPathRX_m585.write_toBC`), well formed, hence
    dead-good (`BC.Ty.DeadGood_m256A.down`); the normed `M` (dead region `∅`) lies on one of its
    transparent paths. -/
theorem DC621.normFull_deadGood {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    (hD : D.WellFormed) {τ : BC.Ty} (hτ : BC.Ty.DeadGood_m256A D Δ.toBC Γh τ) {c c' : Value}
    (hcw : c.toBC.WellFormed D Δ.toBC) {S : PathElems} (hls : c.LoanSpineAlong false S)
    (hg : c.VariantsGuarded_m637)
    {ℓ : LoanId} {α₀ : Lifetime} {a : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrM : Read c S (.mutBorrow ℓ α₀ a τ_p_0 τ_p w))
    (hwM : Write c S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) c') {Α : BC.LftSet}
    (hre : BC.Subtype D Δ.toBC Γh Α c'.toBC τ) :
    BC.Subtype D Δ.toBC Γh ∅ w.toBC τ_p := by
  obtain ⟨S', hRX⟩ := Value.SLPathRX_m585.ofLoanSpine (S.length + 1) (Nat.lt_succ_self _) hls hg
  have hrep := hRX.write_toBC hrM hwM
  have hMw : (Value.mutBorrow ℓ α₀ a τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    hrep.read.wf_m621B hcw
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hrep hMw
  obtain ⟨hpc, hp, hcw', hcl⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hMw
  have hcl₀ : BC.LftVar.ClosedIn [] (BC.LftVar.ofOpt (none : Option Lifetime)) := by
    simp [BC.LftVar.ofOpt, BC.LftVar.ClosedIn]
  have hNw : (BC.Ty.mutBorrow (BC.LftVar.ofOpt none) τ_p w.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hp, hcw', hcl₀⟩
  obtain ⟨hc'w, -⟩ := hrep.wf_m621B hcw hNw (BC.Compat.mutBorrowV_m348A hcl hcl₀ .refl .refl)
  have hdg := BC.Ty.DeadGood_m256A.down hD hre hc'w hτ
  obtain ⟨P'', hP''⟩ := hrep.readNew_m621B.gpath_m621B (D := D)
    (ok := fun g => ¬ BC.LftDead Γh g)
  exact hdg.apply hP'' (.emptyDead rfl)

/-- (m618I T3) **ED-1 for every activated node**: at a root whose BC view is endable in `Γ`, the
    stored type of an activated node read along a pin path is dead-good in `Γ^Ω`. -/
theorem Env.actStored_deadGood_m621B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC Γ) {Q : PathElems} (hpa : root.PinAlong Q)
    {u : Value} {τ_s : BC.Ty} (hr : Read root Q u) (hs : u.actStored = some τ_s) :
    BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) τ_s := by
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfr := hwfL.bindingsWf _ hmem
  have hw := (hwfr.weak hD).toBCWF
  have hdisj := hhw.2.2.1 x root hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hdisj] at hm
    simp at hm
  have hendH := BC.Ty.Endable.hctx_of_not_mem hD hendr hX hw.toL hw.closed
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hg := Value.deadGood_pinAlong_m256A hD hpa hr hwfr (hhw.2.2.2 _ _ hmem)
    (Env.hiddenLive_of_lookup_hctx hl Γ) (BC.Ty.Endable.deadGood_m256A hD hendH hw)
  cases u with
  | activatedResBorrow a τ_p β τ_f w =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hg ⊢
      exact hg.along (.resBorrow .nil)
  | activatedResLoan a τ_p τ_c β τ_f c =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hg ⊢
      exact hg.along (.resLoan .nil)
  | _ => simp [Value.actStored] at hs

/-- (m618I T7, extended to loan spines) **ActNORM's data at an endable root gives `M`'s full
    form**: a NORM of `M` along a loan spine (live reservations allowed) of an activated node's
    content whose written content re-checks against the node's stored type (any index). -/
theorem Env.actNormFullLS_endable_m621B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC Γ) {Q : PathElems} (hpQ : root.PinAlong Q)
    {u c : Value} {τ_s : BC.Ty} (hrQ : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) {S : PathElems} (hls : c.LoanSpineAlong false S)
    {ℓ : LoanId} {α₀ : Lifetime} {a : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w c' : Value}
    (hrM : Read c S (.mutBorrow ℓ α₀ a τ_p_0 τ_p w))
    (hwM : Write c S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) c') {Α : BC.LftSet}
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α c'.toBC τ_s) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p := by
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfu := Value.WellFormed.read_at_spine hrQ (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q hpQ)
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  exact DC621.normFull_deadGood hD (Env.actStored_deadGood_m621B hwfL hhw hget hendr hpQ hrQ hs)
    ((hwfc.weak hD).toBCWF) hls hwfc.variantsGuarded_m638 hrM hwM hre

/-- **The field instance of a fold read along a pin path of an endable root is dead-good**
    (round m348A's argument, `Env.normFullForm_endable_m348A`, as a lemma): the root's view is
    dead-good in `Γ^Ω`, so is the fold's (`Value.deadGood_pinAlong_m256A`), and the field
    instance at the fold's hidden (live) existentials is a transparent ADT step of it. -/
theorem Env.foldField_deadGood_m621B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat}
    {x : String} {root : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC Γ) {Q : PathElems} (hpQ : root.PinAlong Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) {k : Nat}
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω)
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfr := hwfL.bindingsWf _ hmem
  have hw := (hwfr.weak hD).toBCWF
  have hdisj := hhw.2.2.1 x root hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hdisj] at hm
    simp at hm
  have hendH := BC.Ty.Endable.hctx_of_not_mem hD hendr hX hw.toL hw.closed
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hg := Value.deadGood_pinAlong_m256A hD hpQ hrK hwfr (hhw.2.2.2 _ _ hmem)
    (Env.hiddenLive_of_lookup_hctx hl Γ) (BC.Ty.Endable.deadGood_m256A hD hendH hw)
  simp only [Value.toBC, coe_list_ofOpt_m256A] at hg
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hwfK := Value.WellFormed.read_at_spine hrK hwfr hQs
  obtain ⟨T_d', hT', -, -, -, -, -, hex, -, -, -, -, -⟩ := hwfK
  cases hT.unique hT'
  have hηs : ∀ g ∈ ηs.map some, ¬ BC.LftDead (Env.hctx Γ Ω) g := by
    intro g hg' hd
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hg'
    have hlive : η ∈ (Env.hctx Γ Ω).live := (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨p, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
    cases hd with
    | emptyDead h => cases h
    | dead h hn =>
        cases h
        exact hn hlive
  exact hg.along (.adt hT (by simpa using (hex rfl).1) hηs (List.getElem?_eq_getElem hk') .nil)

/-- **`Env.normFullForm_endable_m348A` along any loan spine** (round m621B; live reservations
    crossed): a NORM of `M` in the field `k` of a fold read along a pin path of an endable root,
    the field with `M` normed re-checking against the field instance, gives `M`'s full form. -/
theorem Env.normFullFormLS_endable_m621B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat}
    {x : String} {root : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC Γ) {Q : PathElems} (hpQ : root.PinAlong Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) {k : Nat} {c : Value}
    (hk : vs[k]? = some c) {P' : PathElems} (hls : c.LoanSpineAlong false P')
    {ℓ : LoanId} {α₀ : Lifetime} {a : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w f' : Value}
    (hrM : Read c P' (.mutBorrow ℓ α₀ a τ_p_0 τ_p w))
    (hwM : Write c P' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f') {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {Α : BC.LftSet}
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α f'.toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p := by
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q hpQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkv).weak hD).toBCWF
  exact DC621.normFull_deadGood hD (Env.foldField_deadGood_m621B hwfL hhw hget hendr hpQ hrK hT hk')
    hfwf hls (Values.WellFormed.get hvs k hkv).variantsGuarded_m638 hrM hwM hre

/-- **A NORM-ready decomposition of the violator's path at an endable root gives its full form**
    (round m621B): the decomposition's fold is unanchored (`Read.adt_anchor_none`, pin path), its
    spine crosses no activated node (`act = true` would make the violator's view dead), so
    `Env.normFullFormLS_endable_m621B` applies. -/
theorem Env.normReadyFull_endable_m621B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat}
    {x : String} {root : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC Γ) {P : PathElems} (hpa : root.PinAlong P)
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrM : Read root P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hαd : ¬ BC.LftDead (Env.hctx Γ Ω) (some α)) {H : Lifetime → Prop}
    (hready : root.NormReadyAlong D Δ (Env.hctx Γ Ω) H P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p := by
  obtain ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, f', act, rfl, hrK, hk, hls, hact, -, hwM,
    hre⟩ := hready
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k :: Q) hpa
  have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrK
    hpQ.bot_not_mem
  subst hζ
  obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  have hrf : Read vs[k] Q (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    obtain ⟨m, hm, hmr⟩ := hrM.split
    cases Read.det hm hrK
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkl, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  have hls' : vs[k].LoanSpineAlong false Q := by
    cases act with
    | false => exact hls
    | true =>
        obtain ⟨ℓ', α₀', α', τ₀', τ', w', hr', hd⟩ := hact rfl
        have he := Read.det hr' hrf
        simp only [Value.mutBorrow.injEq] at he
        obtain ⟨-, -, rfl, -⟩ := he
        exact absurd hd hαd
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q₀ hpQ)
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hkl
  exact Env.normFullFormLS_endable_m621B hwfL hhw hget hendr hpQ hrK (List.getElem?_eq_getElem hkl)
    hls' hrf hwM hT hk' (by simpa only [BC.LftCtx.killOpt] using hre T_d hT hk')

end BorrowCheck.LLBCA

end
