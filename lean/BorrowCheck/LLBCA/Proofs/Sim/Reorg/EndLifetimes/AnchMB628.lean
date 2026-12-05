module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchPeel
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

/-!
# The current frame's anchor form, part `mb` (rounds m207B / m625A; moved in round m628A)

Proof-only. `Value.AnchMB_m207B` / `Value.AnchMBP_m207B` (the weakened part `mb` of the per-root form
of `outer_anchor`, ANCH-N, `reports/bc3-wA-m625.md`) and the write lemmas the RC-X anchor gate needs
(`Value.anchor_back_noCfgF_m477A`, `Value.AnchMB_m207B.write_arlNew_m625A`,
`Value.AnchMBP_m207B.write_arlNew_m625A`), moved verbatim (names unchanged) from `ExitLive.lean` and
`CurAnchStepF.lean` to this module BELOW `ExitLive`, so that the RC-X producer's anchor gate at a
visible activated reserved loan (`RCA623.arlTopGate_m628A`, `Reorg/ExitRCCore628.lean`) can be
discharged below `ExitLive` (round m628A, R3 of `reports/bc3-wI-m626.md`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m207B; round m625A: ANCH-N, weakened): part `mb` (OAV) of the per-root form
    of `outer_anchor` (`Value.AnchStored_m151D`) on a root, up to the borrows of view `none`: a
    mutable borrow at a structural path of the given-back value of a visible anchor has its
    initial lifetime in `G` OR its view is `none` (m622I's form A, vetted by m624C). The only part
    the walk reads (`Env.exitLive_arlOther_of_anchStored_m198I`, whose violator has a `some` view);
    the weakening lets an exact realization of a visible activated reserved loan's content (RC-W,
    RC-X) re-derive a borrow with a hidden unprotected `α₀` and the view `none`. -/
def Value.AnchMB_m207B (G : Finset Lifetime) (root : Value) : Prop :=
  ∀ (Q : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
    (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems) (ℓ : LoanId)
    (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    root.VisibleAlong Q → Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
    v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∈ G ∨ α = none

/-- Proof-only (round m207B): part `mb` of the peeled per-root form (`Value.AnchStoredP_m155I`). -/
def Value.AnchMBP_m207B (G : Finset Lifetime) (root : Value) : Prop :=
  root.peelW_m155I.AnchMB_m207B G

/-- The stored form gives the (weakened) part `mb` (round m625A). -/
theorem Value.AnchStored_m151D.anchMB_m625A {G : Finset Lifetime} {root : Value}
    (h : root.AnchStored_m151D G) : root.AnchMB_m207B G :=
  fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm =>
    .inl (h.mb Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm)

theorem Value.AnchStoredP_m155I.toMBP_m207B {G : Finset Lifetime} {root : Value}
    (h : root.AnchStoredP_m155I G) : root.AnchMBP_m207B G :=
  Value.AnchStored_m151D.anchMB_m625A h

/-- The peeled part `mb` gives part `mb` of the root (the `mb` half of
    `Value.AnchStoredP_m155I.toStored`). -/
theorem Value.AnchMBP_m207B.toMB {G : Finset Lifetime} {root : Value}
    (h : root.AnchMBP_m207B G) : root.AnchMB_m207B G := by
  intro Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm
  obtain ⟨Q', hr', hv'⟩ := Read.peelW_vis_m155I hr hvis
  simp only [Value.peelW_m155I] at hr'
  obtain ⟨hm', hR'⟩ := Read.peelW_struct_m155I hm hR
  simp only [Value.peelW_m155I] at hm'
  exact h Q' a τ_p₁ τ_c₁ β τ_f γ _ R ℓ α₀ α τ_p_0 τ_p _ hv' hr' hR' hm'

/-- `Value.anchor_back_noCfg_m154D` with the activated-reserved-loan exclusion asked only of the
    read node's content (round m477A): a written node that is an activated reserved loan, but not
    with the content `c` of the configuration read in the target, is allowed. -/
theorem Value.anchor_back_noCfgF_m477A {root out old nt : Value} {W : PathElems}
    (hr : Read root W old) (hw : Write root W nt out)
    (hvis : ∀ e c, nt.visibleChildAt e = some c → e = .loan ∧ c = old)
    {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value} (harl : nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hvis' : out.VisibleAlong Q)
    (hrQ : Read out Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) :
    ∃ Q₀ c₀, root.VisibleAlong Q₀ ∧ Read root Q₀ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∧
      (c₀ = c ∨ ∃ Z, W = Q₀ ++ .loan :: Z ∧ Write c₀ Z nt c) := by
  rcases hw.read_cases hrQ with ⟨hdisj, hr₀⟩ | ⟨S, rfl, hnS⟩ | ⟨S, hWS, hSne, old', hold', hwo⟩
  · exact ⟨Q, c, (hw.visibleAlong_iff Q fun e S he => hdisj.1 ⟨e :: S, he.symm⟩).mp hvis',
      hr₀, .inl rfl⟩
  · cases S with
    | nil => exact absurd (Read.det (.base rfl rfl) hnS) harl
    | cons e T =>
        obtain ⟨hvW, hvS⟩ := (Read.visibleAlong_append hw.readback (e :: T)).mp hvis'
        obtain ⟨c', hc', hcv⟩ := Value.visibleAlong_cons.mp hvS
        obtain ⟨he, hco⟩ := hvis e c' hc'
        obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hnS
        have hdc : d = c' :=
          Option.some.inj (hd.symm.trans (Value.childAt_of_visibleChildAt hc'))
        rw [hdc, hco] at hdT
        rw [hco] at hcv
        have hvW₀ : root.VisibleAlong W := (hw.visibleAlong_iff W fun e' S' h' => by
          have := congrArg List.length h'
          simp at this).mp hvW
        exact ⟨W ++ T, c, (Read.visibleAlong_append hr T).mpr ⟨hvW₀, hcv⟩, hr.append hdT,
          .inl rfl⟩
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨c₀, rfl, hwc, rfl⟩ := Write.cons_inv_arl_m154D hwo
        refine ⟨Q, c₀, (hw.visibleAlong_iff Q fun e' S' h' => ?_).mp hvis', hold',
          .inr ⟨S, hWS, hwc⟩⟩
        have := congrArg List.length h'
        rw [hWS] at this
        simp at this

/-- `Value.AnchMB_m207B.write_noCfgG_m211B` with the activated-reserved-loan exclusion replaced by
    a premise on the WRITTEN node when it is an activated reserved loan holding a fake mutable loan
    (round m625A, ANCH-N; generalizes `Value.AnchMB_m207B.write_noCfgGF_m477A`): every mutable
    borrow at a structural path of its given-back value has `α₀ ∈ G` or the view `none`. -/
theorem Value.AnchMB_m207B.write_arlNew_m625A {G : Finset Lifetime} {root out old nt : Value}
    {W : PathElems} (h : root.AnchMB_m207B G) (hr : Read root W old)
    (hw : Write root W nt out)
    (hvis : ∀ e c, nt.visibleChildAt e = some c → e = .loan ∧ c = old)
    (hnew : ∀ a τ_p₁ τ_c₁ β τ_f γ v,
      nt = .activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v) →
      ∀ R ℓ α₀ α τ_p_0 τ_p w, v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        α₀ ∈ G ∨ α = none)
    (hfml : ∀ γ v, nt ≠ .fakeMutLoan γ v)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    out.AnchMB_m207B G := by
  intro Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis' hrQ hR hrM
  by_cases heq : nt = .activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)
  · exact hnew a τ_p₁ τ_c₁ β τ_f γ v heq R ℓ α₀ α τ_p_0 τ_p w hR hrM
  obtain ⟨Q₀, c₀, hv₀, hr₀, hrel⟩ :=
    Value.anchor_back_noCfgF_m477A hr hw hvis heq hvis' hrQ
  rcases hrel with rfl | ⟨Z, -, hwc⟩
  · exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR hrM
  · cases Z with
    | nil =>
        have hc : nt = .fakeMutLoan γ v := Read.det hwc.readback (.base rfl rfl)
        exact absurd hc (hfml γ v)
    | cons e Z =>
        obtain ⟨v₀, rfl, hwv, -⟩ := Write.cons_inv_fakeMutLoan_m154D hwc
        rcases hwv.read_cases hrM with ⟨hdisj, hr₁⟩ | ⟨S, rfl, hnS⟩ |
          ⟨S, hZS, hSne, m, hm, hwm⟩
        · have hR₀ : v₀.StructAlong R := Value.StructAlong.of_visibleAlong_m151D
            ((hwv.visibleAlong_iff R fun e S he => hdisj.left ⟨e :: S, he.symm⟩).mp
              hR.visibleAlong_m151D) hR.edges_m151D
          exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR₀ hr₁
        · cases S with
          | nil =>
              exact absurd (Read.det (.base rfl rfl) hnS) (hmb ℓ α₀ α τ_p_0 τ_p w)
          | cons e' S =>
              have hvz := (Read.visibleAlong_append hwv.readback (e' :: S)).mp
                hR.visibleAlong_m151D
              obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvz.right
              have he' := (hvis e' c' hc').left
              rcases hR.edges_m151D e' (List.mem_append_right Z List.mem_cons_self) with
                h1 | ⟨i, h1⟩
              · rw [he'] at h1
                cases h1
              · rw [he'] at h1
                cases h1
        · cases S with
          | nil => exact absurd rfl hSne
          | cons e' S =>
              obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwm
              have hR₀ : v₀.StructAlong R := Value.StructAlong.of_visibleAlong_m151D
                ((hwv.visibleAlong_iff R fun e'' S'' he => by
                  have := congrArg List.length he
                  rw [hZS] at this
                  simp at this).mp hR.visibleAlong_m151D) hR.edges_m151D
              exact h Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w₀ hv₀ hr₀ hR₀ hm

/-- **A leaf write of an activated reserved loan keeps the peeled part `mb`** given the borrows of
    its new given-back value (round m625A, ANCH-N; `Value.AnchMBP_m207B.write_leaf_m211B` without
    the activated-reserved-loan exclusion): RC-W at a visible activated reserved loan. -/
theorem Value.AnchMBP_m207B.write_arlNew_m625A {G : Finset Lifetime}
    {root out old nt : Value} {W : PathElems} (h : root.AnchMBP_m207B G)
    (hw : Write root W nt out) (hr : Read root W old)
    (hv : ∀ e, nt.visibleChildAt e = none)
    (hnew : ∀ a τ_p₁ τ_c₁ β τ_f γ v,
      nt.peelW_m155I = .activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v) →
      ∀ R ℓ α₀ α τ_p_0 τ_p w, v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        α₀ ∈ G ∨ α = none) :
    out.AnchMBP_m207B G := by
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  have hv' := Value.leaf_peelW_vis_m160A hv
  unfold Value.AnchMBP_m207B at h ⊢
  refine h.write_arlNew_m625A (hr' old hr) hw' (fun e c hc => ?_) hnew
    (fun γ v he => ?_) (fun ℓ α₀ α τ_p_0 τ_p w he => ?_)
  · rw [hv' e] at hc
    cases hc
  · have := hv' .loan
    rw [he] at this
    simp [Value.visibleChildAt] at this
  · have := hv' .deref
    rw [he] at this
    simp [Value.visibleChildAt] at this

end BorrowCheck.LLBCA

end
