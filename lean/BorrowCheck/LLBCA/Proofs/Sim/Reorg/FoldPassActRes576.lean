module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.X12DR565
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActChain481
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActSlr514
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFFNormAct574
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrRun576
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ResDescF584

/-!
# R-CHR-A′-P: the pass's activated leaf through live reservations (round m582A, Agent A of m576I)

`reports/bc3-wA-m582.md`; plan `reports/bc3-wI-m576.md` (round R2, Agent A, class A4 = PA3 + PA7
of `reports/bc3-wI-m560.md`). The pass's activated chain walk (`fold_pass_actChainAt_m481A`) reads
the subject `M` only along `Value.SLPathFP` paths of an activated node's content: a live
reservation `RL(true)` on the content path stops it, and the ACT-LIFT candidate
(`Env.PassActSlrCand_m514B`) asks X2's data, which no descent delivered.

Here the content's re-check against the node's stored type is descended along ANY loan spine of
the content (RES-DESC, `Value.resDesc_m515I`, as the End exit's RR4 `Env.actResDesc_m556A`), with
the pass's NORM-goodness at the node (no lifetime of the stored type `NormBad` for `M`'s view) in
place of the exit's hidden-view facts:

* `Env.actResDescP_m582A` — the analysis: an activated (R) candidate, the activated WRAP-V, the
  normed re-check (ActNORM's data), the ACT-LIFT candidate (an X2 crossing: its data ARE the
  candidate's, `Env.PassActSlrCand_m514B`), or the stale-index leftover (HbvNF through
  reservations, `Env.HbvNFR_m582A`, with a live `γ ≤ a` below a member of the node's index).
  Dead-Right is tried before HbvNF (`BC.SubtypeTF.reachedCongrDR4_m565B`).
* `fold_pass_actRes_m582A` — the producer: every outcome but the leftover is a pass step with
  progress (`fold_pass_actCandR_m481A`, `fold_pass_wrapVAnyCand_m435A`, `fold_pass_actNorm_m481A`,
  `fold_pass_actSlr_m514B`); the conclusion is `Env.PassProgress`'s body written out (the wiring
  round proves `PassProgress` by `id`), or `Env.ActResHbvNF_m582A`.
* `Env.PassActShapeR_m582A` / `fold_pass_actShapeR_m582A` — the shape form (the twin of
  `Env.PassActShapeG_m481A` with a loan-spine content segment and no fold below the node).

Proof-only; no rule or invariant changed. Not imported by the pass yet (wiring round).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### HbvNF through live reservations -/

/-- Proof-only (round m582A): **HbvNF on the composite's reached outcome** — the twin of
    `Env.HbvNFTr_m565B` for RES-DESC (the target's lifetimes among `τ`'s, a `Write`-based rebuild
    along the loan spine `P` of `v`, as `Env.HidBelowViewR_m515I`): `u ≤ &β mut (τ'_p | τ'_c)` at
    the reached index `Α'`, the image region `β` DEAD, a `Hd` lifetime `γ ≤ a` below a member of
    `Α'`, `u` NOT forgettable at `Α'` (no Dead-Right) and the normed view NOT below the image at
    `Α'` (no NORM). Round m584A (HIDE-NORM's retarget): every live `γ ≤ a` below a member of `Α'` is
    below a member of the start index `Α` and below every crossed mutable borrow's view and live
    reservation's region (`Value.CrossV_m584A`; the producer runs the filter-tracking RES-DESC
    `Value.resDescF_m584A`). -/
def Env.HbvNFR_m582A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γh : BC.LftCtx)
    (Hd : Lifetime → Prop) (Α : BC.LftSet) (v : Value) (τ : BC.Ty) (P : PathElems) (u : BC.Ty)
    (a : Lifetime) : Prop :=
  ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Α' : BC.LftSet),
    BC.SubtypeTF D Δ Γh Α' u (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ (.mutBorrow β τ'_p τ'_c) ∧
    (BC.Ty.mutBorrow β τ'_p τ'_c).lifetimes ⊆ τ.lifetimes ∧ BC.LftSet.ArlBound Γh Α τ Α' ∧
    (∀ N' v', Write v P N' v' → BC.SubtypeTF D Δ Γh Α' N'.toBC (.mutBorrow β τ'_p τ'_c) →
      BC.SubtypeTF D Δ Γh Α v'.toBC τ) ∧
    BC.LftDead Γh β ∧
    (∃ γ, Hd γ ∧ BC.LftLe Γh (some γ) (some a) ∧ ∃ b ∈ Α', BC.LftLe Γh (some γ) b) ∧
    ¬ BC.Forgettable D Δ Γh Α' false u ∧
    (∀ (τ_p τ_c : BC.Ty), u = .mutBorrow (some a : Option Lifetime) τ_p τ_c →
      ¬ BC.SubtypeTF D Δ Γh Α' (.mutBorrow (none : Option Lifetime) τ_p τ_c)
        (.mutBorrow β τ'_p τ'_c)) ∧
    ∀ γ ∈ Γh.live, BC.LftLe Γh (some γ) (some a) → ∀ b ∈ Α', BC.LftLe Γh (some γ) b →
      (∃ μ ∈ Α, BC.LftLe Γh (some γ) μ) ∧ Value.CrossV_m584A Γh γ v P

/-- HbvNF through reservations is a HID-BELOW-VIEW on the composite. -/
theorem Env.HbvNFR_m582A.toHbvR {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} {Α : BC.LftSet} {v : Value} {τ : BC.Ty} {P : PathElems} {u : BC.Ty}
    {a : Lifetime} (h : Env.HbvNFR_m582A D Δ Γh Hd Α v τ P u a) :
    Env.HidBelowViewR_m515I D Δ Γh Hd Α v τ P u a := by
  obtain ⟨β, p, c, Β, hs, ht, hT, hB, hr, -, ⟨γ, hγ, hγa, b, hb, hγb⟩, -, -⟩ := h
  exact ⟨β, p, c, Β, hs, ht, hT, hB, hr, γ, hγ, hγa, .inr ⟨b, hb, hγb⟩⟩

/-- **HbvNF through reservations is refuted at a good start index** (VIS-NO-HBV's core,
    `Env.visNoHbvR_core_m515I`). -/
theorem Env.HbvNFR_m582A.not_of_good {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} {Α : BC.LftSet} {v : Value} {τ : BC.Ty} {P : PathElems} {u : BC.Ty}
    {a : Lifetime}
    (hA : ∀ μ ∈ Α, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) → ¬ BC.LftLe Γh (some γ) μ)
    (hτ : ∀ l ∈ τ.lifetimes, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) →
      ¬ BC.LftLe Γh (some γ) (some l))
    (hnone : ∀ γ, Hd γ → ¬ BC.LftLe Γh (some γ) none) :
    ¬ Env.HbvNFR_m582A D Δ Γh Hd Α v τ P u a :=
  fun h => Env.visNoHbvR_core_m515I hA hτ hnone h.toHbvR

/-! ### The analysis -/

/-- **The pass's activated leaf through live reservations** (round m582A; the pass twin of the End
    exit's RR4 analysis `Env.actResDesc_m556A`, with the pass's NORM-goodness `hτok` at the node in
    place of the exit's hidden-view facts): the current-frame subject `M = MB(ℓ, α₀, a, …)` read
    along ANY loan spine `P'` of the content `c` of the activated node `u` read at the folded spine
    `Q` of the current-frame binding `i` (stored type `τ_s`, no lifetime of `τ_s` `NormBad` for `a`).
    RES-DESC of `c ≤ τ_s` along `P'` (`Value.resDesc_m515I`) ends in:
    * a node judgement at a prefix (a crossed reservation included): WRAP-V or an activated (R)
      candidate (`Env.actNodeJCandW_m556A`, `Env.actS1Cand_m556A`);
    * `M` reached: Bot / RightForget / SharedBorrow-Dead-Right at `M` as above; at a mutable-borrow
      target, Dead-Right first (`BC.SubtypeTF.reachedCongrDR4_m565B`): the region case is refuted by
      `hτok`, Dead-Right is a node judgement at `M`, the normed twin is ActNORM's data, and HbvNF is
      the leftover — its live `γ ≤ a` is below a member of `u`'s index (the descent's bound, the
      other two alternatives refuted by `hτok` and the liveness of `γ`);
    * X2 at a crossed reservation: the ACT-LIFT candidate `Env.PassActSlrCand_m514B` (its core,
      `Compat`, guard, continuation and rebuild are X2's data and the descent's rebuild). -/
theorem Env.actResDescP_m582A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    {Q P' : PathElems} {u c : Value} {τ_s : BC.Ty} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hls : c.LoanSpineAlong false P')
    (hrM : Read c P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ Ω) a (some y)) :
    Env.ActHasCandRAt_m230I D Δ Γ Ω root Q u c P' ∨
      Env.ActWrapVAnyCand_m433A D Δ Γ Ω root (Q ++ .loan :: P') ∨
      Env.ActNormData_m433A D Δ Γ Ω root Q u c P' ℓ α₀ τ_p_0 τ_p w ∨
      Env.PassActSlrCand_m514B D Δ Γ Ω ∨
      ((∃ μ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q, ∃ γ ∈ (Env.hctx Γ Ω).live,
          BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) ∧ BC.LftLe (Env.hctx Γ Ω) (some γ) μ) ∧
        Env.HbvNFR_m582A D Δ.toBC (Env.hctx Γ Ω) (· ∈ (Env.hctx Γ Ω).live)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c τ_s P'
          (.mutBorrow (some a : Option Lifetime) τ_p w.toBC) a) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hfty : τ_s.WellFormed D Δ.toBC := Value.actStored_tyWf_m473A hs hwfu
  have hcwf : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  set Γh := Env.hctx Γ Ω with hΓh
  set Α₀ := Value.alphaAt Γh ∅ root Q with hΑ₀
  have hty : BC.Subtype D Δ.toBC Γh Α₀ c.toBC τ_s := Value.actStored_hasType_m556A hs hc hwfu
  have hout := Value.resDescF_m584A hD _ P' (Nat.lt_succ_self _) c _ Α₀ τ_s hls
    hwfc.variantsGuarded_m638 hrM hcwf
    (hty.toTransFree hD hcwf)
  /- a node judgement at a loan-spine prefix: an (R) candidate or WRAP-V -/
  have hnode : ∀ (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet), P' = R₁ ++ R₂ →
      Read c R₁ N →
      (∀ (ρ : Option Lifetime) (τ' : BC.Ty), t = .mutLoan (BC.LftVar.ofOpt ρ) τ' →
        t.lifetimes ⊆ τ_s.lifetimes) →
      (((∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c) ∨
        ∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ') → t.WellFormed D Δ.toBC) →
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t →
      (∀ N' c', Write c R₁ N' c' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
        BC.SubtypeTF D Δ.toBC Γh Α₀ c'.toBC τ_s) →
      Env.ActHasCandRAt_m230I D Δ Γ Ω root Q u c P' ∨
        Env.ActWrapVAnyCand_m433A D Δ Γ Ω root (Q ++ .loan :: P') := by
    intro R₁ R₂ N t Α' hR hrN hρs htw hj hrb
    have hls₁ : c.LoanSpineAlong false R₁ := by
      rw [hR] at hls
      exact Value.LoanSpineAlong.prefix_m518B hls
    rcases Env.actNodeJCandW_m556A (R₂ := R₂) hwf hhw hget hQ hrK hs hc hls₁ hrN hρs htw hj hrb
      with hfwv | ⟨Rm, R₃, C, c', hR₂, hcand⟩ | ⟨hshape, hnm⟩
    · refine .inr ?_
      rw [hR]
      exact hfwv
    · exact .inl ⟨R₁ ++ Rm, R₃, τ_s, C, C.toBC, c', by rw [hR, hR₂, List.append_assoc], hs,
        hcand⟩
    · obtain ⟨Rm, R₃, C, c', hR₂, hcand⟩ := Env.actS1Cand_m556A hwf hhw hget hQ hrK hs hc
        (hR ▸ hls) (hR ▸ hrM) hrN hj hshape hrb hnm
      exact .inl ⟨R₁ ++ Rm, R₃, τ_s, C, C.toBC, c', by rw [hR, hR₂, List.append_assoc], hs,
        hcand⟩
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      .mutBorrow (none : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  rcases hout with ⟨N, t, Α', hrN, hst, htg, hT', hB, hFv, hrb⟩ |
    ⟨R₁, R₂, N, t, Α', hR, hrN, hj, htg, hT', hB, hrb⟩ |
    ⟨P₁, P₂, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, t, Α', hR, hrRL, hx2, htg, hT', hB, hrb⟩
  · /- `M` reached -/
    cases Read.det hrN hrM
    rw [hto] at hst
    have hnodeM := fun (t : BC.Ty) (Α' : BC.LftSet) =>
      hnode P' [] (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) t Α' (List.append_nil P').symm hrM
    rcases BC.SubtypeTF.reachedMBTrR_m473A (σ := .mutBorrow (some a : Option Lifetime) τ_p w.toBC)
        (P := []) (τ := t) (Α := Α') _ (Nat.lt_succ_self t.size) hst .refl .nil .refl
        (fun w' σ' hr hw => by cases hr; exact hw) with
      ⟨A, Α'', hjb, hrbb⟩ | ⟨ρ, τ'', Α'', hρ, hkill, hfg, hTr, hrbr⟩ |
      ⟨t', Α'', htg', hrb', ⟨⟨β, τ'', rfl, hd⟩, hfB, hcomp⟩⟩ |
      ⟨β, P, C, Α'', hjc, htg', hT'', hB'', hrb'⟩
    · rcases hnodeM _ Α'' (fun _ _ h => by cases h) (fun hb => by
          rcases hb with ⟨_, _, _, h⟩ | ⟨_, _, h⟩
          · cases h
          · cases h)
          (.inl ⟨A, rfl, by rw [hto]; exact hjb⟩)
          (fun N' c' hw hN' => hrb N' c' hw (hrbb _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases hnodeM _ Α'' (fun _ _ _ => hTr.lifetimes_subset.trans hT') (fun hb => by
          rcases hb with ⟨_, _, _, h⟩ | ⟨_, _, h⟩
          · cases h
          · cases h)
          (.inr (.inl ⟨ρ, τ'', rfl, hρ, by rw [hto]; exact hkill, by rw [hto]; exact hfg⟩))
          (fun N' c' hw hN' => hrb N' c' hw (hrbr _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases hnodeM _ Α'' (fun _ _ h => by cases h) (fun _ => (htg.trans htg').1 hD hfty)
          (.inr (.inr ⟨.inr ⟨β, τ'', rfl, hd⟩, by rw [hto]; exact hfB, by rw [hto]; exact hcomp⟩))
          (fun N' c' hw hN' => hrb N' c' hw (hrb' _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · have htgM := htg.trans htg'
      have hlt : (BC.Ty.mutBorrow β P C).lifetimes ⊆ τ_s.lifetimes :=
        hT''.lifetimes_subset.trans hT'
      have hBM : BC.LftSet.ArlBound Γh Α₀ τ_s Α'' := BC.LftSet.ArlBound.trans hB hB'' hT'
      rcases BC.SubtypeTF.reachedCongrDR4_m565B (Hd := (· ∈ Γh.live)) hD hjc (htgM.1 hD hfty)
          (fun γ hγ _ => hγ) with
        ⟨γ, hγ, hγa, rfl⟩ | ⟨hβ, ⟨γ, hγ, -, hγa, b, hb, hγb⟩, hnf, hnN⟩ | ⟨hβ, hfg, hcomp⟩ | hN
      · /- the region case: `γ` is a lifetime of `τ_s`, `NormBad` -/
        have hmemγ : γ ∈ (BC.Ty.mutBorrow (some γ : Option Lifetime) P C).lifetimes := by
          simp [BC.Ty.lifetimes]
        exact (hτok γ (hlt hmemγ) ⟨γ, hγ, hγa, .refl⟩).elim
      · /- HbvNF: the leftover, at a stale index of `u` -/
        refine .inr (.inr (.inr (.inr ⟨?_, β, P, C, Α'', hjc, htgM, hlt, hBM,
          fun N' c' hw hN' => hrb N' c' hw (hrb' _ _ .nil hN'), hβ, ⟨γ, hγ, hγa, b, hb, hγb⟩,
          hnf, fun p q hu => ?_, fun g hgl hga b' hb' hgb' =>
            ⟨BC.LftSet.ArlBound.below_m584A hBM (Hd := (· ∈ Γh.live)) (fun _ h _ => h)
              (fun l hl g' hg' hg'a hle => hτok l hl ⟨g', hg', hg'a, hle⟩) hgl hga hb' hgb',
              (hFv.trans hB'' hT').crossV hgl hb' hgb'
                fun l hl hle => hτok l hl ⟨g, hgl, hga, hle⟩⟩⟩)))
        · obtain ⟨δ, hbδ, hδ⟩ := hBM b hb
          have hγδ := BC.LftLe.trans hγb hbδ
          rcases hδ with hδ | hδ
          · exact ⟨δ, hδ, γ, hγ, hγa, hγδ⟩
          · cases δ with
            | none =>
                exact (BC.LftLiveOpt.not_le_none (show BC.LftLiveOpt Γh (some γ) from hγ)
                  hγδ).elim
            | some z => exact (hτok z (hδ z rfl) ⟨γ, hγ, hγa, hγδ⟩).elim
        · simp only [BC.Ty.mutBorrow.injEq] at hu
          obtain ⟨-, rfl, rfl⟩ := hu
          exact hnN
      · /- Dead-Right at `M` -/
        rcases hnodeM _ Α'' (fun _ _ h => by cases h) (fun _ => htgM.1 hD hfty)
            (.inr (.inr ⟨.inl ⟨β, P, C, rfl, hβ⟩, by rw [hto]; exact hfg,
              by rw [hto]; exact hcomp⟩))
            (fun N' c' hw hN' => hrb N' c' hw (hrb' _ _ .nil hN')) with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · /- the NORM of `M` re-checks the content: ActNORM's data -/
        obtain ⟨c', hW⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
        exact .inr (.inr (.inl ⟨τ_s, c', hs, hls, hW,
          (hrb _ _ hW (hrb' _ _ .nil (by rw [hton]; exact hN))).toSubtype⟩))
  · /- a node judgement at a prefix -/
    rcases hnode R₁ R₂ N t Α' hR hrN (fun _ _ _ => hT') (fun _ => htg.1 hD hfty) hj hrb with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · /- X2 at a crossed reservation: ACT-LIFT, its data X2's own -/
    have hls₁ : c.LoanSpineAlong false P₁ := by
      rw [hR] at hls
      exact Value.LoanSpineAlong.prefix_m518B hls
    obtain ⟨e, t', -, -, hcore, hce, hg, hcont, -, hcl⟩ := hx2
    exact .inr (.inr (.inr (.inl ⟨i, x, root, Q, u, c, τ_s, P₁, ℓ', a₀', a', σ_p, w', vis, b₀, b,
      σ_f, σs, Α', e, t', hcur, hget, hQ, hrK, hs, hc, hls₁, hrRL, hcore, hce, hg, hcont,
      fun n' c' hw hn' => (hrb n' c' hw (hcl _ hn')).toSubtype⟩)))

/-! ### The producer -/

/-- Proof-only (round m582A): `Env.PassProgress`'s body (`FoldPassRun.lean`), restated below the pass
    file (the two are the same proposition: `Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 ↔ …` by
    `Iff.rfl`). -/
def Env.PassProgressB_m582A (Ω Ω_n : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime)
    (τ_p_0 : BC.Ty) : Prop :=
  Ω_n.rlTrueCount < Ω.rlTrueCount ∨ (Ω_n.rlTrueCount = Ω.rlTrueCount ∧
    (Ω_n.openMbCount < Ω.openMbCount ∨ (Ω_n.openMbCount = Ω.openMbCount ∧ ((∃ τ_p' w',
      EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p' w') ∧
      ¬ Ω_n.VisiblePath π_b ∧ Ω_n.PinnablePath α₀ π_b) ∨
      Ω_n.arlCount_m282B < Ω.arlCount_m282B))))

/-- Proof-only (round m582A): **the leftover of the pass's activated leaf through reservations** —
    HbvNF at the subject `M` (view `a`) read along the LOAN SPINE `S` (live reservations crossed) of
    the content `c` of the activated node `u` read at the pin path `Q` (stored type `τ_s`): the
    node's LLBCα index is STALE (a live `γ ≤ a` below a member of it) and RES-DESC reaches `M` at a
    dead image with neither Dead-Right nor NORM available (`Env.HbvNFR_m582A`). The loan-spine twin
    of (L5) `Env.ActHbvNF_m565B`: class A5 (PA5, stale index) of `reports/bc3-wI-m576.md`, not A4. -/
def Env.ActResHbvNF_m582A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) : Prop :=
  ∃ (Q S : PathElems) (u c : Value) (τ_s : BC.Ty) (ℓ : LoanId) (α₀ a : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    π.projs = Q ++ .loan :: S ∧ Read root Q u ∧ root.PinAlong Q ∧ u.actStored = some τ_s ∧
    u.childAt .loan = some c ∧ c.LoanSpineAlong false S ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
    (∃ μ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q, ∃ γ ∈ (Env.hctx Γ Ω).live,
      BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) ∧ BC.LftLe (Env.hctx Γ Ω) (some γ) μ) ∧
    Env.HbvNFR_m582A D Δ.toBC (Env.hctx Γ Ω) (· ∈ (Env.hctx Γ Ω).live)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c τ_s S
      (.mutBorrow (some a : Option Lifetime) τ_p w.toBC) a

/-- **The pass's activated leaf through live reservations is a step with progress, or the
    stale-index leftover** (round m582A; R-CHR-A′-P of `reports/bc3-wI-m576.md`, class A4 = PA3 +
    PA7): the current-frame subject `M` (view `a`) at the path `Q ++ loan :: S` below the activated
    node `u` read at `Q` (stored type `τ_s`, content `c`, `S` ANY loan spine of `c` — live
    reservations `RL(true)` crossed, no fold or activated node below `u`), with the pass's
    NORM-goodness at `u` (no lifetime of `τ_s` `NormBad` for `a`). By `Env.actResDescP_m582A`:
    * an activated (R) candidate: the `⊥`-wrap (`fold_pass_actCandR_m481A`; `rlTrueCount =`,
      `openMbCount ↓`);
    * the activated WRAP-V (`fold_pass_wrapVAnyCand_m435A`; `rlTrueCount =`, `openMbCount ↓`);
    * ActNORM (`fold_pass_actNorm_m481A`; both counts kept, `M` dead, invisible, pinnable);
    * X2 at a crossed reservation: ACT-LIFT (`fold_pass_actSlr_m514B`; `rlTrueCount ↓`);
    * otherwise the leftover `Env.ActResHbvNF_m582A` (stale index, class A5).
    The step's progress is `Env.PassProgressB_m582A` (= `Env.PassProgress`, stated downstream in
    `FoldPassRun.lean`; the wiring proves it by `id`). -/
theorem fold_pass_actRes_m582A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    {Q S : PathElems} {u c : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: S) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hls : c.LoanSpineAlong false S)
    (hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧
      Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
      Env.ActResHbvNF_m582A D Δ Γ₀ Ω root π_b := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: S) (hπ ▸ hpa)
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hrcM : Read c S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have hr := hrr
    rw [hπ] at hr
    obtain ⟨m₁, hm₁, hmr⟩ := hr.split
    cases Read.det hm₁ hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hmr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  rcases Env.actResDescP_m582A hwf hhw hget hcur hQs hrK hs hc hls hrcM hτok with
    hR | hV | hN | hAS | ⟨hst, hnf⟩
  · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ hrK hc hR
    exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_wrapVAnyCand_m435A hinv hdvp hcur hget hrr hpa
      (by rw [hπ]; exact hV)
    exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  · obtain ⟨Ω', hstep, hrl, hmb, hrd, hnv, hpn⟩ :=
      fold_pass_actNorm_m481A hinv hdvp hcur hget hrr hpa hpin hπ hrK hc hN
    exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inr ⟨hmb, .inl ⟨τ_p, w, hrd, hnv, hpn⟩⟩⟩⟩
  · obtain ⟨Ω', hstep, hrl⟩ := fold_pass_actSlr_m514B hinv hdvp hAS
    exact .inl ⟨Ω', hstep, .inl hrl⟩
  · exact .inr ⟨Q, S, u, c, τ_s, ℓ, α₀, a, τ_p_0, τ_p, w, hπ, hrK, hpQ, hs, hc, hls, hrr, hst, hnf⟩

/-- **At a NORM-good index of the node, the leaf through reservations is always a step** (round
    m582A; `fold_pass_actRes_m582A` with the leftover refuted: its stale witness is a `NormBad` member
    of the node's index). In particular when `u` is the binding's root (`Q = []`, index `∅`). -/
theorem fold_pass_actResG_m582A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    {Q S : PathElems} {u c : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: S) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hls : c.LoanSpineAlong false S)
    (hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hΑ : BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q)) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: S) (hπ ▸ hpa)
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hrcM : Read c S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have hr := hrr
    rw [hπ] at hr
    obtain ⟨m₁, hm₁, hmr⟩ := hr.split
    cases Read.det hm₁ hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hmr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  rcases Env.actResDescP_m582A hwf hhw hget hcur hQs hrK hs hc hls hrcM hτok with
    hR | hV | hN | hAS | ⟨⟨μ, hμ, γ, hγ, hγa, hγμ⟩, -⟩
  · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ hrK hc hR
    exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_wrapVAnyCand_m435A hinv hdvp hcur hget hrr hpa
      (by rw [hπ]; exact hV)
    exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  · obtain ⟨Ω', hstep, hrl, hmb, hrd, hnv, hpn⟩ :=
      fold_pass_actNorm_m481A hinv hdvp hcur hget hrr hpa hpin hπ hrK hc hN
    exact ⟨Ω', hstep, .inr ⟨hrl, .inr ⟨hmb, .inl ⟨τ_p, w, hrd, hnv, hpn⟩⟩⟩⟩
  · obtain ⟨Ω', hstep, hrl⟩ := fold_pass_actSlr_m514B hinv hdvp hAS
    exact ⟨Ω', hstep, .inl hrl⟩
  · exact (hΑ μ hμ ⟨γ, hγ, hγa, hγμ⟩).elim

/-- Proof-only (round m582A): **the pass's activated shape through reservations** — the twin of
    `Env.PassActShapeG_m481A` with a LOAN-SPINE content segment (live reservations crossed, no fold
    below the node): the subject (view `a`) at `Q ++ loan :: S` below an activated node `u` read at
    `Q` (any activated node of the path whose content segment to the subject is a loan spine —
    in particular the residue's case A, `u` the innermost opaque node), no lifetime of `u`'s stored
    type `NormBad` for `a`. -/
def Env.PassActShapeR_m582A (Γ₀ : BC.LftCtx) (Ω : Env) (root : Value) (π : Path) (a : Lifetime) :
    Prop :=
  ∃ (Q S : PathElems) (u c : Value) (τ_s : BC.Ty),
    π.projs = Q ++ .loan :: S ∧ Read root Q u ∧ u.actStored = some τ_s ∧
    u.childAt .loan = some c ∧ c.LoanSpineAlong false S ∧
    ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)

/-- **The pass's activated shape through reservations is a step with progress, or the stale-index
    leftover** (round m582A; `fold_pass_actRes_m582A` with the data read off
    `Env.PassActShapeR_m582A`). -/
theorem fold_pass_actShapeR_m582A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    (hsh : Env.PassActShapeR_m582A Γ₀ Ω root π_b a) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧
      Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
      Env.ActResHbvNF_m582A D Δ Γ₀ Ω root π_b := by
  obtain ⟨Q, S, u, c, τ_s, hπ, hrK, hs, hc, hls, hτok⟩ := hsh
  exact fold_pass_actRes_m582A hinv hdvp hcur hget hrr hpa hpin hπ hrK hs hc hls hτok

/-! ### The activated level of the chain through reservations (a fold below the node)

When the subject lies below a nested fold `K` of the activated node's content and the content's
segment to `K` crosses live reservations (`Env.ExitChainLR_m527B`'s first level read in ACTIVATED
content), RES-DESC of the stored typing along the segment ends in a node judgement (WRAP-V, an (R)
candidate, WRAP-K / WRAP-BOX through reservations), X2 (ACT-LIFT) or the reached `K`; at a pass state
with no ActNUNFOLD candidate (`¬ Env.ActUnfoldCand_m574B`, the residue's `hnUF`), `K`'s constructor
has existentials, so its image is an ADT header whose index-free relaxation data is admissible
(G2 of `reports/bc3-wI-m576.md`): ActNRAISE (`fold_pass_actRelax_m481A`) to the image, then the
fold-level walk through reservations below `K` (`fold_pass_chainAtLR_m527B`, in `FoldPassRun.lean`:
the wiring round), whose index is good when the node's index is. -/

/-- **`BC.SubtypeTF.reachedAdtTr_m460A` with the node-judgement outcome tracked** (round m582A): the
    judged target `t'` is a target node of `τ` and tracked along `P` (so a RightForget region at the
    reached fold is a lifetime of `τ`). -/
theorem BC.SubtypeTF.reachedAdtTrR_m582A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {T : String} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} :
    ∀ (m : Nat) {Α' : BC.LftSet} {t : BC.Ty}, t.size < m →
      BC.SubtypeTF D Δ Γ Α' (.adt T (αs.map BC.LftVar.ofOpt) τs) t →
      BC.SubtypeTF.DescTgt_m186B D Δ τ t →
      BC.Ty.TgtAlong_m457I D τ P t → BC.LftSet.ArlBound Γ Α τ Α' →
      (∀ w σ', BC.Ty.LoanReplaceFP σ P (.adt T (αs.map BC.LftVar.ofOpt) τs) w σ' →
        BC.SubtypeTF D Δ Γ Α' w t → BC.SubtypeTF D Δ Γ Α σ' τ) →
      (∃ (t' : BC.Ty) (Α'' : BC.LftSet),
        BC.SubtypeTF.ArlPreJ D Δ Γ Α'' (.adt T (αs.map BC.LftVar.ofOpt) τs) t' ∧
        BC.SubtypeTF.DescTgt_m186B D Δ τ t' ∧ BC.Ty.TgtAlong_m457I D τ P t' ∧
        ∀ w σ', BC.Ty.LoanReplaceFP σ P (.adt T (αs.map BC.LftVar.ofOpt) τs) w σ' →
          BC.SubtypeTF D Δ Γ Α'' w t' → BC.SubtypeTF D Δ Γ Α σ' τ) ∨
      (∃ (t' : BC.Ty) (Α'' : BC.LftSet),
        ((∃ (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
            t' = .adt T (αs'.map BC.LftVar.ofOpt) τs') ∨
          (∃ (τs' υs : List BC.Ty), t' = .cons T 0 τs' υs) ∨
          ∃ (τs' : List BC.Ty) (V' : List (Option (List BC.Ty))), t' = .variants T τs' V') ∧
        BC.SubtypeTF D Δ Γ Α'' (.adt T (αs.map BC.LftVar.ofOpt) τs) t' ∧
        BC.SubtypeTF.DescTgt_m186B D Δ τ t' ∧ BC.Ty.TgtAlong_m457I D τ P t' ∧
        BC.LftSet.ArlBound Γ Α τ Α'' ∧
        ∀ w σ', BC.Ty.LoanReplaceFP σ P (.adt T (αs.map BC.LftVar.ofOpt) τs) w σ' →
          BC.SubtypeTF D Δ Γ Α'' w t' → BC.SubtypeTF D Δ Γ Α σ' τ) := by
  intro m
  induction m with
  | zero =>
      intro Α' t ht
      exact absurd ht (Nat.not_lt_zero _)
  | succ m ih =>
  intro Α' t ht h htg hT hB hrb
  have h₀ := h
  cases h with
  | refl he =>
      subst he
      exact .inr ⟨_, Α', .inl ⟨αs, τs, rfl⟩, h₀, htg, hT, hB, hrb⟩
  | adt h0 h1 =>
      simp only [BC.Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      subst h1
      exact .inr ⟨_, Α', .inl ⟨_, _, rfl⟩, h₀, htg, hT, hB, hrb⟩
  | adtStructAdt _ h0 h1 =>
      simp only [BC.Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      subst h1
      exact .inr ⟨_, Α', .inl ⟨_, _, rfl⟩, h₀, htg, hT, hB, hrb⟩
  | adtStruct _ h0 h1 =>
      simp only [BC.Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      subst h1
      exact .inr ⟨_, Α', .inr (.inl ⟨_, _, rfl⟩), h₀, htg, hT, hB, hrb⟩
  | adtVariants h0 h1 =>
      simp only [BC.Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      subst h1
      exact .inr ⟨_, Α', .inr (.inr ⟨_, _, rfl⟩), h₀, htg, hT, hB, hrb⟩
  | bot h0 h1 =>
      subst h1
      exact .inl ⟨_, Α', .inl ⟨_, rfl, h₀⟩, htg, hT, hrb⟩
  | mutBorrowDeadRight h1 hd hf _ hcomp =>
      subst h1
      exact .inl ⟨_, Α', .inr (.inr ⟨.inl ⟨_, _, _, rfl, hd⟩, hf, hcomp⟩), htg, hT, hrb⟩
  | shrBorrowDeadRight h1 hd hf hcomp =>
      subst h1
      exact .inl ⟨_, Α', .inr (.inr ⟨.inr ⟨_, _, rfl, hd⟩, hf, hcomp⟩), htg, hT, hrb⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h1
      by_cases hρ : BC.LftDead Γ ρ
      · rw [BC.LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [BC.Ty.size] at ht
          omega
        rw [← h0] at hsub
        exact ih hlt hsub (htg.trans .mutLoan) (hT.append_nil (.peelMut .nil)) hB
          fun w σ' hr hw => hrb w σ' hr (.mutLoanRight rfl rfl hw)
      · rw [← h0] at hsub hf
        exact .inl ⟨_, Α', .inr (.inl ⟨ρ, τ', by simp only [BC.LftVar.monadLift_eq_ofOpt], hρ,
          hsub, hf⟩), htg, hT, hrb⟩
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h1
      rw [← h0] at hsub
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      exact ih hlt hsub (htg.trans .mutLoan) (hT.append_nil (.peelMut .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.mutLoanRight rfl rfl hw)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h1
      rw [← h0] at hsub
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      refine ih hlt hsub (htg.trans .shrLoan) (hT.append_nil (.peelShr .nil))
        (hB.insert_of_mem_m457I fun z hz => hT.lifetimes_subset ?_)
        fun w σ' hr hw => hrb w σ' hr (.shrLoanRight rfl rfl hw)
      subst hz
      simp [BC.Ty.lifetimes]
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      have hlt : BC.Ty.size (.mutLoan (β >>= fun b => pure (BC.LftVar.free b)) τ_f) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resLoan) (hT.append_nil (.peelRes .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.resLoanRight rfl hd hc₁ hc₂ hw hw₁ hw₂)
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : BC.Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resBorrow) (hT.append_nil (.peelRB .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.resBorrowRight rfl hw hwτ)
  | _ => simp only [reduceCtorEq] at *

/-- **WRAP-K / WRAP-BOX through live reservations, in activated content** (round m582A; the
    loan-spine twin of `Env.actWrapKCand_m477A`, by `Env.actWrapIdxCoreW_m556A`): the descent of the
    stored typing of the activated node `u` judges the node `N` (at the loan-spine prefix `R₁` of its
    content) by Subtype-Bot or a Dead-Right borrow rule, with no mutable borrow on `N`'s `SLPathFP`
    continuation along `R₂ ++ U`, and `N`'s segment `R₂` (a LOAN SPINE, live reservations allowed) ends
    at the unanchored fold `X`. A live reservation on the segment is not forgettable outside an
    indirection, so a box lies between `N` and it (WRAP-BOX); otherwise the segment is an `SLPathFP`
    path: WRAP-BOX at its first box, or WRAP-K of `X` when `X`'s declaration is no one-constructor
    existential-free struct (`BC.Forgettable.adtIndexFree_m464I`); left: that struct, below no box. -/
theorem Env.actWrapKCandW_m582A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q R₁ R₂ U : PathElems} {u c N : Value} {τ_s : BC.Ty}
    {t : BC.Ty} {Α' : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hls₁ : c.LoanSpineAlong false R₁) (hrN : Read c R₁ N) (hls₂ : N.LoanSpineAlong false R₂)
    (hrX : Read N R₂ (.adt T n false (some (αs, θ)) τs vs ηs none φ)) (hT : D.HasTypeDecl T T_d)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ N'' c'', Write c R₁ N'' c'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c''.toBC τ_s)
    (hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ ++ U = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) :
    (∃ (Rm R₃ : PathElems) (C c' : Value), R₂ = Rm ++ R₃ ∧
      Env.ActWrapCandR_m230I D Δ Γ Ω root Q c τ_s (R₁ ++ Rm) C C.toBC c') ∨
    (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [] ∧
      ∃ P₂, N.SLPathFP R₂ P₂ ∧ BC.PathElem.deref ∉ P₂) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  set Γh := Env.hctx Γ Ω
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hnwfN := Value.WellFormed.read_at_spine hrN hwfc (Value.LoanSpineAlong.foldedSpine R₁ hls₁)
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  -- the node's forgettability at the descent's index and the leaf
  obtain ⟨hfN, hJ⟩ : BC.Forgettable D Δ.toBC Γh Α' false N.toBC ∧
      ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC Γh Α' false N' →
        BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC Γh Α' N' t := by
    rcases hj with ⟨A, rfl, hjb⟩ | ⟨ρ, τ', rfl, -⟩ | ⟨hdead, hfB, hcomp⟩
    · obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD hwN hjb
      exact ⟨hfBC, fun N' _ hf' hc' => .bot rfl rfl hf' (hcA.trans hc') hwA⟩
    · exfalso
      rcases hsh with ⟨A, hA⟩ | ⟨β, τ'_p, τ'_c, hb | hb⟩
      · cases hA
      · cases hb
      · cases hb
    · exact ⟨hfB, fun N' _ hf' hc' =>
        BC.SubtypeTF.drLeaf_m410I (hcomp.wf_fwd hD hwN) hdead hcomp N' hf' hc'⟩
  rcases Value.LoanSpineAlong.splitRes_m515I R₂ N hls₂ hnwfN.variantsGuarded_m638 with ⟨P₂, hsp⟩ |
    ⟨Rr, Rrest, Pr, ℓ', a₀, a, σ_p, v_c, vis, b₀, b, σ_f, σs, rfl, hsr, hru, -⟩
  · /- no reservation on the segment: WRAP-K, WRAP-BOX, or the struct -/
    rcases hsp.firstDeref_m476A with hnd | ⟨Rb, Rr', Pb, Pr', d, hRb, -, hnd, hsb, hrb, hdk⟩
    · by_cases hst : T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []
      · exact .inr ⟨hst.1, hst.2, P₂, hsp, hnd⟩
      · obtain ⟨c', hcand⟩ := Env.actWrapIdxCoreW_m556A hwf hhw hget hQ hrK hs hc hls₁ hrN hsp hrX
          hnd
          (fun hwC Α'' hf Α => by
            rw [Value.toBC_adt_folded_m460A] at hwC hf ⊢
            exact BC.Forgettable.adtIndexFree_m464I hD hT hst hwC hf Α)
          hfN hJ hreb
        exact .inl ⟨R₂, [], _, c', by simp, hcand⟩
    · rcases hdk with ⟨v, rfl⟩ | ⟨ℓc, αc₀, αc, τc_0, τc, wc, rfl⟩
      · obtain ⟨c', hcand⟩ := Env.actWrapIdxCoreW_m556A hwf hhw hget hQ hrK hs hc hls₁ hrN hsb hrb
          hnd
          (fun hwC Α'' hf Α => by
            simp only [Value.toBC] at hwC hf ⊢
            exact BC.Forgettable.box_anyIndex_m476A hD hwC hf Α)
          hfN hJ hreb
        exact .inl ⟨Rb, .deref :: Rr', _, c', hRb, hcand⟩
      · exact absurd ⟨Rb, .deref :: Rr' ++ U, Pb, ℓc, αc₀, αc, τc_0, τc, wc, by rw [hRb]; simp,
          hsb, hrb⟩ hno
  · /- a live reservation on the segment: a box lies above it (WRAP-BOX) -/
    rcases hsr.firstDeref_m476A with hnd | ⟨Rb, Rr', Pb, Pr', d, rfl, -, hnd, hsb, hrb, hdk⟩
    · exfalso
      obtain ⟨Α'', hfu⟩ := (hsr.read_toBC hru).forgettableND_m476A hD hnd hwN hfN
      have hwu := (hsr.read_toBC hru).wellFormed hwN
      rw [Value.toBC_resLoanTrue_m515I] at hfu hwu
      obtain ⟨b', rfl, hb'⟩ := Env.actResLive_m556A hwf hget hQ hrK hs hc
        (Value.LoanSpineAlong.append_m518B R₁ hls₁ hrN hsr.loanSpine) (hrN.append hru)
      exact BC.resLoan_not_forg_out_m515I hD hwu (BC.LftLive.not_dead_m518B hb') hfu
    · rcases hdk with ⟨v, rfl⟩ | ⟨ℓc, αc₀, αc, τc_0, τc, wc, rfl⟩
      · obtain ⟨c', hcand⟩ := Env.actWrapIdxCoreW_m556A hwf hhw hget hQ hrK hs hc hls₁ hrN hsb hrb
          hnd
          (fun hwC Α'' hf Α => by
            simp only [Value.toBC] at hwC hf ⊢
            exact BC.Forgettable.box_anyIndex_m476A hD hwC hf Α)
          hfN hJ hreb
        exact .inl ⟨Rb, .deref :: Rr' ++ .loan :: Rrest, _, c', by simp, hcand⟩
      · exact absurd ⟨Rb, .deref :: Rr' ++ .loan :: Rrest ++ U, Pb, ℓc, αc₀, αc, τc_0, τc, wc,
          by simp, hsb, hrb⟩ hno

/-- **The LLBCα index along a loan spine stays NORM-good** (round m582A; the index argument of
    `fold_pass_chainAtLR_m527B`, `Value.alphaAt_good_loanSpine_m527B` with RES-DESC's shared-loan
    bounds): good at the start, every crossed visible shared loan bounded by the start index or a
    NormBad-free lifetime of the target. -/
theorem Value.normIdxOK_loanSpine_m582A {Γh : BC.LftCtx} {a : Lifetime} {Α₀ : BC.LftSet}
    {τ : BC.Ty} {c : Value} {R : PathElems} (hR : c.LoanSpineAlong false R)
    (hSL : Value.SLBAlong_m527B Γh Α₀ τ c R) (hΑ : BC.NormIdxOK Γh a Α₀)
    (hτok : ∀ y ∈ τ.lifetimes, ¬ BC.NormBad Γh a (some y)) :
    BC.NormIdxOK Γh a (Value.alphaAt Γh Α₀ c R) := by
  refine Value.alphaAt_good_loanSpine_m527B (G := fun μ => ¬ BC.NormBad Γh a μ)
    (fun _ _ hxb hb ⟨γ, hγ, hγa, hγx⟩ => hb ⟨γ, hγ, hγa, hγx.trans hxb⟩) R hR hΑ
    fun R₁ R₂ ℓ' α' v hR' hr' => ?_
  rcases hSL R₁ R₂ ℓ' α' v hR' hr' with hd | ⟨y, hxy, hy | hy⟩
  · rintro ⟨γ, hγ, -, hγα⟩
    obtain ⟨z, hz, hzl⟩ := BC.LftLiveOpt.iff_exists.mp
      (BC.LftLiveOpt.of_le (show BC.LftLiveOpt Γh (some γ) from hγ) hγα)
    rcases hd with ⟨hz', hn⟩ | hn
    · cases hz.symm.trans hz'
      exact hn hzl
    · cases hz.symm.trans hn
  · exact fun hbad => hΑ y hy (hbad.mono_foldPassL hxy)
  · cases y with
    | none => exact fun hbad => BC.NormBad.not_none (hbad.mono_foldPassL hxy)
    | some z => exact fun hbad => hτok z (hy z rfl) (hbad.mono_foldPassL hxy)

/-- Proof-only (round m582A): **the fold-level continuation through reservations** (the
    `Env.ExitChainLR_m527B` twin of `Env.PassActFoldCont_m481A`), relative to the walk's starting
    state `Ω` and the activated node's index `Αu` there: at `Ω₁` (both counts of `Ω` kept, activated
    reserved loans kept, folds not raised, `Γ^Ω` kept) the subject lies in the field `k` of the
    unanchored fold read at `P` (just re-headed by ActNRAISE), the field holding a loan-spine chain
    through reservations to the subject; the fold's header names no `NormBad` lifetime, and its index
    is `NormIdxOK` whenever the activated node's was — the inputs of the pass's fold-level walk through
    reservations `fold_pass_chainAtLR_m527B` (`FoldPassRun.lean`; the wiring round). -/
def Env.PassActFoldContR_m582A (D : BC.DeclCtx) (Γ₀ : BC.LftCtx) (Ω : Env) (π_b : Path)
    (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (Αu : BC.LftSet) (Ω₁ : Env) :
    Prop :=
  Ω₁.rlTrueCount = Ω.rlTrueCount ∧ Ω₁.openMbCount = Ω.openMbCount ∧
  Ω₁.arlCount_m282B = Ω.arlCount_m282B ∧ Ω₁.foldCount_m533B ≤ Ω.foldCount_m533B ∧
  π_b.pos < Ω₁.curFrame.bindings.length ∧ Env.hctx Γ₀ Ω₁ = Env.hctx Γ₀ Ω ∧
  ∃ (x₁ : String) (root₁ : Value) (P S : PathElems) (k : Nat) (Tn : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl) (f : Value),
    Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
    Read root₁ π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
    Ω₁.PinnablePath α₀ π_b ∧ π_b.projs = P ++ .field k :: S ∧
    Read root₁ P (.adt Tn n false (some (αs, θ)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    Env.ExitChainLR_m527B f S ∧ D.HasTypeDecl Tn T_d ∧
    k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length ∧
    (∀ y ∈ (Value.adt Tn n false (some (αs, θ)) τs vs ηs none φ).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx Γ₀ Ω₁) a (some y)) ∧
    (BC.NormIdxOK (Env.hctx Γ₀ Ω) a Αu →
      BC.NormIdxOK (Env.hctx Γ₀ Ω₁) a (Value.alphaAt (Env.hctx Γ₀ Ω₁) ∅ root₁ P))

/-- **The activated level of the chain through reservations** (round m582A; R-CHR-A′-P, the first
    level of `Env.ExitChainLR_m527B` read in ACTIVATED content — the loan-spine twin of the step case of
    `fold_pass_actChainAt_m481A`): the current-frame subject `M` (view `a`) at `Q ++ loan :: S` below
    the activated node `u` read at `Q` (stored type `τ_s`, content `c`), `S` a loan-spine chain through
    reservations and unanchored folds (`Env.ExitChainLR_m527B c S`), no lifetime of `τ_s` `NormBad`
    for `a`, and no ActNUNFOLD candidate (`¬ Env.ActUnfoldCand_m574B D Ω`: every fold at a loan spine
    of current-frame activated content has existentials). Then:
    * no fold below `u` (`leaf`): `fold_pass_actRes_m582A` — a step with progress, or the
      stale-index leftover `Env.ActResHbvNF_m582A`;
    * a fold `K` at the loan spine `R` of `c` (`step`): RES-DESC with shared-loan bounds
      (`Value.resDescS_m527B`) of `c ≤ τ_s` along `R`: a node judgement is WRAP-V or an (R)
      candidate (`Env.actNodeJCandW_m556A`), or WRAP-K / WRAP-BOX through reservations
      (`Env.actWrapKCandW_m582A`; `K` is no existential-free struct); X2 is ACT-LIFT
      (`fold_pass_actSlr_m514B`); `K` reached: a judgement at `K` as above (`BC.SubtypeTF.reachedAdtTrR_m582A`
      tracks its region), a constructed image is impossible (`K` no struct), and an ADT image is
      admissible as the new header with its index-free relaxation data (`BC.SubtypeTF.relaxData_m420A`,
      first disjunct: G2 of `reports/bc3-wI-m576.md`; valid and NormBad-free as lifetimes of `τ_s`):
      ActNRAISE (`fold_pass_actRelax_m481A`, counts kept), then the fold-level continuation
      `Env.PassActFoldContR_m582A`. -/
theorem fold_pass_actChainLR_m582A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    {Q S : PathElems} {u c : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: S) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hch : Env.ExitChainLR_m527B c S)
    (hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hnU : ¬ Env.ActUnfoldCand_m574B D Ω) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
      Env.ActResHbvNF_m582A D Δ Γ₀ Ω root π_b ∨
      ∃ Ω₁, Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
        Env.PassActFoldContR_m582A D Γ₀ Ω π_b ℓ α₀ a τ_p_0 τ_p w
          (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) Ω₁ := by
  cases hch with
  | leaf hls =>
      rcases fold_pass_actRes_m582A hinv hdvp hcur hget hrr hpa hpin hπ hrK hs hc hls hτok with
        h | h
      · exact .inl h
      · exact .inr (.inl h)
  | @step _ R S₁ k₁ T₁ n₁ αs₁ θ₁ τs₁ vs₁ ηs₁ φ₁ f₁ hR hK₁ hf₁ hnext =>
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong Q :=
    Value.PinAlong.prefix (B := .loan :: (R ++ .field k₁ :: S₁)) (hπ ▸ hpa)
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  set Γh := Env.hctx Γ₀ Ω with hΓh
  set Α₀ := Value.alphaAt Γh ∅ root Q with hΑ₀
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hfty : τ_s.WellFormed D Δ.toBC := Value.actStored_tyWf_m473A hs hwfu
  have hcwf : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hty : BC.Subtype D Δ.toBC Γh Α₀ c.toBC τ_s := Value.actStored_hasType_m556A hs hc hwfu
  have hwfKi := Value.WellFormed.read_at_spine hK₁ hwfc (Value.LoanSpineAlong.foldedSpine R hR)
  obtain ⟨T_d₁, hT₁, -, -, -, hn₁, -, hc2, hlen, -, -, -, hτwf⟩ := id hwfKi
  /- `K` has existentials (no ActNUNFOLD candidate), so it is no one-constructor struct -/
  have hnS : T_d₁.ctorExists n₁ ≠ [] := by
    intro hex
    have hηs : ηs₁ = [] := by
      have hl' := (hc2 rfl).1
      rw [hex] at hl'
      exact List.eq_nil_of_length_eq_zero hl'
    subst hηs
    exact hnU ⟨π_b.pos, x, root, u, c, Q, R, τ_s, T₁, n₁, αs₁, θ₁, τs₁, vs₁, φ₁, T_d₁, hcur, hget,
      hQs, hrK, hs, hc, hR, hK₁, hT₁, hex⟩
  have hnStr : ¬ (T_d₁.constructors.length = 1 ∧ T_d₁.ctorExists 0 = []) := by
    rintro ⟨h1, h0⟩
    have hn0 : n₁ = 0 := by omega
    subst hn0
    exact hnS h0
  /- the candidates as steps with progress -/
  have hRo : ∀ {P' : PathElems}, π_b.projs = Q ++ .loan :: P' →
      Env.ActHasCandRAt_m230I D Δ Γ₀ Ω root Q u c P' →
      ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0 :=
    fun hπ' hR' => by
      obtain ⟨Ω', hstep, hrl, hlt⟩ :=
        fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ' hrK hc hR'
      exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  have hWVo : Env.ActWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs →
      ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0 :=
    fun hV => by
      obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_wrapVAnyCand_m435A hinv hdvp hcur hget hrr hpa hV
      exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  have hnodeOut : ∀ (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet),
      R = R₁ ++ R₂ → Read c R₁ N → t.lifetimes ⊆ τ_s.lifetimes →
      (((∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c) ∨
        ∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ') → t.WellFormed D Δ.toBC) →
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t →
      (∀ N' c', Write c R₁ N' c' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
        BC.SubtypeTF D Δ.toBC Γh Α₀ c'.toBC τ_s) →
      ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
    intro R₁ R₂ N t Α' hRe hrN hTl htw hj hrb
    have hR' := hR
    rw [hRe] at hR'
    have hls₁ : c.LoanSpineAlong false R₁ := Value.LoanSpineAlong.prefix_m518B hR'
    have hπ₁ : π_b.projs = Q ++ .loan :: (R₁ ++ (R₂ ++ .field k₁ :: S₁)) := by
      rw [hπ, hRe, List.append_assoc]
    rcases Env.actNodeJCandW_m556A (R₂ := R₂ ++ .field k₁ :: S₁) hwf hhw hget hQs hrK hs hc hls₁
        hrN (fun _ _ _ => hTl) htw hj hrb with hfwv | ⟨Rm, R₃, C, c', hR₂, hcand⟩ | ⟨hsh, hno⟩
    · exact hWVo (by rw [hπ₁]; exact hfwv)
    · exact hRo hπ₁ ⟨R₁ ++ Rm, R₃, τ_s, C, C.toBC, c', by rw [hR₂, List.append_assoc], hs, hcand⟩
    · have hls₂ : N.LoanSpineAlong false R₂ := Value.LoanSpineAlong.suffix_m518B R₁ hR' hrN
      have hrNK : Read N R₂ (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) := by
        have hK' := hK₁
        rw [hRe] at hK'
        obtain ⟨N₁, hN₁, hN₁K⟩ := hK'.split
        cases Read.det hN₁ hrN
        exact hN₁K
      rcases Env.actWrapKCandW_m582A (U := .field k₁ :: S₁) hwf hhw hget hQs hrK hs hc hls₁ hrN
          hls₂ hrNK hT₁ hj hsh hrb hno with ⟨Rm, R₃, C, c', hR₂, hcand⟩ | ⟨h1, h0, -⟩
      · exact hRo hπ₁ ⟨R₁ ++ Rm, R₃ ++ .field k₁ :: S₁, τ_s, C, C.toBC, c',
          by rw [hR₂]; simp, hs, hcand⟩
      · exact (hnStr ⟨h1, h0⟩).elim
  /- RES-DESC (with shared-loan bounds) of the stored typing along `R` -/
  rcases Value.resDescS_m527B hD _ R (Nat.lt_succ_self _) c _ Α₀ τ_s hR hwfc.variantsGuarded_m638
      hK₁ hcwf
      (hty.toTransFree hD hcwf) with
    ⟨N, t, Β, hrN, hsK, hDt, hTl, hB, hSL, hr⟩ |
    ⟨R₁, R₂, N, t, Β, hRe, hrN, hj, hDt, hTl, hB, hr⟩ |
    ⟨P₁, P₂, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, t, Β, hRe, hrRL, hx2, hDt, hTl, hB, hr⟩
  rotate_left
  · -- a node judgement strictly above (or at) `K` on `R`
    exact .inl (hnodeOut R₁ R₂ N t Β hRe hrN hTl (fun _ => hDt.1 hD hfty) hj hr)
  · -- X2 at a reservation crossed by `R`: ACT-LIFT
    have hls₁ : c.LoanSpineAlong false P₁ := by
      have h := hR
      rw [hRe] at h
      exact Value.LoanSpineAlong.prefix_m518B h
    obtain ⟨e, t', -, -, hcore, hce, hg, hcont, -, hcl⟩ := hx2
    obtain ⟨Ω', hstep, hrl⟩ := fold_pass_actSlr_m514B hinv hdvp ⟨π_b.pos, x, root, Q, u, c, τ_s,
      P₁, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, Β, e, t', hcur, hget, hQs, hrK, hs, hc, hls₁,
      hrRL, hcore, hce, hg, hcont, fun n' c' hw hn' => (hr n' c' hw (hcl _ hn')).toSubtype⟩
    exact .inl ⟨Ω', hstep, .inl hrl⟩
  -- the descent reaches `K`
  cases Read.det hrN hK₁
  have hKto := Value.toBC_adt_folded_m460A T₁ n₁ αs₁ θ₁ τs₁ vs₁ ηs₁ none φ₁
  rw [hKto] at hsK
  rcases BC.SubtypeTF.reachedAdtTrR_m582A (σ := .adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁) (P := [])
      (τ := t) (Α := Β) _ (Nat.lt_succ_self t.size) hsK .refl .nil .refl
      (fun w₁ σ₁ hr₁ hw₁ => by cases hr₁; exact hw₁) with
    ⟨t', Α'', hjK, hDtK, hTgK, hrbK⟩ | ⟨t', Α'', himg, hsub, -, hTg', -, hrb'⟩
  · -- a node judgement at `K` itself
    rw [← hKto] at hjK
    exact .inl (hnodeOut R [] _ t' Α'' (List.append_nil R).symm hK₁
      (hTgK.lifetimes_subset.trans hTl) (fun _ => (hDt.trans hDtK).1 hD hfty) hjK
      (fun N' c' hw hN' => hr N' c' hw (hrbK _ _ .nil hN')))
  have hTl' : t'.lifetimes ⊆ τ_s.lifetimes := hTg'.lifetimes_subset.trans hTl
  rcases himg with ⟨αs', τs', rfl⟩ | ⟨τs', υs, rfl⟩ | ⟨τs', V', rfl⟩
  rotate_left
  · exact (hnStr (BC.SubtypeTF.adt_cons_struct_m476A hT₁ hsub)).elim
  · exact (hnStr (BC.SubtypeTF.adt_variants_struct_m639 hT₁ hsub)).elim
  rcases BC.SubtypeTF.relaxData_m420A hT₁ hτwf hsub with hd | ⟨hone, hex, -⟩
  swap
  · exact (hnStr ⟨hone, hex⟩).elim
  /- the image is an admissible header (G2): valid and NormBad-free, lifetimes of `τ_s` -/
  have halu : u.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrK
  have huV : u.toBC.ValidLifetimes Γh := toBC_allLive (hwfu.weak hD) halu rfl
  have himgV : (BC.Ty.adt T₁ (αs'.map BC.LftVar.ofOpt) τs').ValidLifetimes Γh :=
    BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun α hα =>
      BC.Ty.allValidLifetimes_iff_lifetimes.mp huV α
        (Value.actStored_lifetimes_m473A hs (hTl' hα))
  obtain ⟨hα'v, hτ'v⟩ := BC.Ty.ValidLifetimes_adt.mp himgV
  have hαval : ∀ a' ∈ αs', BC.LftValid Γh a' := fun a' ha' =>
    BC.LftValidV_ofOpt.mp (hα'v _ (List.mem_map_of_mem ha'))
  /- ActNRAISE `K ↦ K'` (the image as header) in activated content -/
  obtain ⟨c', hwP⟩ := read_write_exists hK₁ (.adt T₁ n₁ false (some (αs', θ₁)) τs' vs₁ ηs₁ none φ₁)
  have hK'to := Value.toBC_adt_folded_m460A T₁ n₁ αs' θ₁ τs' vs₁ ηs₁ none φ₁
  have hre : BC.Subtype D Δ.toBC Γh Α₀ c'.toBC τ_s :=
    (hr _ _ hwP (hrb' _ _ .nil (by rw [hK'to]; exact .refl rfl))).toSubtype
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  obtain ⟨-, hw₁, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hK₁ hwP
  have hstepR : Env.PassActRelax_m481A D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, Q, u, c, c', τ_s, R, T₁, n₁, αs₁, αs', θ₁, τs₁, τs', vs₁, ηs₁, φ₁, T_d₁, hget,
      hQs, hrK, hwK, hs, hc, hwfu, hR, hK₁, hwP, hT₁, .inl hd, hαval, hτ'v, hre, hcur, rfl⟩
  obtain ⟨hstep₁, hrl₁, hmb₁⟩ := fold_pass_actRelax_m481A (A := A) hinv hdvp hstepR
  have hhid₁ := hstep₁.2.2.2.2.1
  have hanc₁ := hstep₁.2.2.2.2.2.1
  obtain ⟨hΘ₁, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hhid₁ hanc₁
  have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_update]
    exact hcur
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hrKR : Read root (Q ++ .loan :: R) (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    hrK.append (Read.cons_iff.mpr ⟨c, hc, hK₁⟩)
  have hchK : ∀ e, (Value.adt T₁ n₁ false (some (αs', θ₁)) τs' vs₁ ηs₁ none φ₁).childAt e =
      (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).childAt e := fun e => by
    cases e with
    | _ => rfl
  have hπN' : π_b.projs = (Q ++ .loan :: R) ++ .field k₁ :: S₁ := by
    rw [hπ]
    simp
  have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hπN'] at hrr ⊢
    exact Write.read_below_foldPass hrKR hw₁ hchK (by simp) hrr
  have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
    obtain ⟨x', root', hget', hpa₀⟩ := hpin
    rw [hget] at hget'
    cases hget'
    refine ⟨x, out, hget₁, ?_⟩
    have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
    rw [hπN'] at hpa₀' ⊢
    have h := Write.pinnableAlong_header_foldPass hrKR hw₁ hchK id hpa₀'
    intro P₁ e P₂ y hs' hy hb
    refine h P₁ e P₂ y hs' hy ?_
    simpa only [hchain] using hb
  have hpa₁ : out.PinAlong π_b.projs := by
    obtain ⟨_, _, hg, hpp⟩ := hpin₁
    rw [hget₁] at hg
    cases hg
    exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
  have hk₁ : k₁ < (T_d₁.fieldTypesExists n₁ αs' τs' (ηs₁.map some)).length := by
    obtain ⟨hkv₁, -⟩ := List.getElem?_eq_some_iff.mp hf₁
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    have hkK : k₁ < (T_d₁.fieldTypesExists n₁ αs₁ τs₁ (ηs₁.map some)).length := hlen ▸ hkv₁
    simpa only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hkK
  obtain ⟨harl₁, hfc₁⟩ := Env.nodeWrite_arlFold_m574B hget hrKR hw₁ rfl (le_of_eq rfl)
  have hidx : Value.alphaAt Γh ∅ out (Q ++ .loan :: R) = Value.alphaAt Γh Α₀ c R :=
    Value.alphaAt_actWrite_m571A hwK hs hwP
  refine .inr (.inr ⟨Ω.update π_b.pos out, hstep₁, hrl₁, hmb₁, harl₁, hfc₁, hcur₁, hΘ₁, x, out,
    Q ++ .loan :: R, S₁, k₁, T₁, n₁, αs', θ₁, τs', vs₁, ηs₁, φ₁, T_d₁, f₁, hget₁, hrr₁, hpa₁,
    hpin₁, hπN', hw₁.readback, hf₁, hnext, hT₁, hk₁, ?_, ?_⟩)
  · rw [hΘ₁, hK'to]
    exact fun l hl => hτok l (hTl' hl)
  · intro hΑ
    rw [hΘ₁, hidx]
    exact Value.normIdxOK_loanSpine_m582A hR hSL hΑ hτok


/-! ### DR-RUN-P's top segment through live reservations (the A4 leftover of round m578A)

DR-RUN-P (`fold_pass_drRunA_m576A`) starts at the GOOD activated node `u` whose content reaches the
first stale activated level `X` along an `SLPathFP` path. When that segment crosses live reservations,
RES-DESC of `u`'s stored typing along the loan spine reaches `X` (through X1 crossings, the rebuild by
`Write`) — the chain below `X` is unchanged — or ends in a node judgement (WRAP-V, an (R) candidate,
WRAP-BOX) or X2 (ACT-LIFT). Reservations crossed BETWEEN two stale levels, or between the last level and
`M`, are not covered (the chain's BC layer `BC.CongrX_m571A` has no reserved-loan-current step). -/

/-- **WRAP-BOX through live reservations, any end node** (round m582A; `Env.actWrapKCandW_m582A`
    without the WRAP-K case): the node `N` (loan-spine prefix `R₁` of the activated content) judged by
    Subtype-Bot / Dead-Right, no mutable borrow on its `SLPathFP` continuation along `R₂ ++ U`, its
    segment `R₂` a loan spine: a live reservation on the segment forces a box above it (WRAP-BOX), else
    WRAP-BOX at the first box of the `SLPathFP` segment; left: an `SLPathFP` segment with no box. -/
theorem Env.actWrapBoxCandW_m582A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q R₁ R₂ U : PathElems} {u c N : Value} {τ_s : BC.Ty}
    {t : BC.Ty} {Α' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hls₁ : c.LoanSpineAlong false R₁) (hrN : Read c R₁ N) (hls₂ : N.LoanSpineAlong false R₂)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ N'' c'', Write c R₁ N'' c'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c''.toBC τ_s)
    (hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ ++ U = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) :
    (∃ (Rm R₃ : PathElems) (C c' : Value), R₂ = Rm ++ R₃ ∧
      Env.ActWrapCandR_m230I D Δ Γ Ω root Q c τ_s (R₁ ++ Rm) C C.toBC c') ∨
    ∃ P₂, N.SLPathFP R₂ P₂ ∧ BC.PathElem.deref ∉ P₂ := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  set Γh := Env.hctx Γ Ω
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hnwfN := Value.WellFormed.read_at_spine hrN hwfc (Value.LoanSpineAlong.foldedSpine R₁ hls₁)
  have hwN : N.toBC.WellFormed D Δ.toBC := (hnwfN.weak hD).toBCWF
  obtain ⟨hfN, hJ⟩ : BC.Forgettable D Δ.toBC Γh Α' false N.toBC ∧
      ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC Γh Α' false N' →
        BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC Γh Α' N' t := by
    rcases hj with ⟨A, rfl, hjb⟩ | ⟨ρ, τ', rfl, -⟩ | ⟨hdead, hfB, hcomp⟩
    · obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD hwN hjb
      exact ⟨hfBC, fun N' _ hf' hc' => .bot rfl rfl hf' (hcA.trans hc') hwA⟩
    · exfalso
      rcases hsh with ⟨A, hA⟩ | ⟨β, τ'_p, τ'_c, hb | hb⟩
      · cases hA
      · cases hb
      · cases hb
    · exact ⟨hfB, fun N' _ hf' hc' =>
        BC.SubtypeTF.drLeaf_m410I (hcomp.wf_fwd hD hwN) hdead hcomp N' hf' hc'⟩
  rcases Value.LoanSpineAlong.splitRes_m515I R₂ N hls₂ hnwfN.variantsGuarded_m638 with ⟨P₂, hsp⟩ |
    ⟨Rr, Rrest, Pr, ℓ', a₀, a, σ_p, v_c, vis, b₀, b, σ_f, σs, rfl, hsr, hru, -⟩
  · rcases hsp.firstDeref_m476A with hnd | ⟨Rb, Rr', Pb, Pr', d, hRb, -, hnd, hsb, hrb, hdk⟩
    · exact .inr ⟨P₂, hsp, hnd⟩
    · rcases hdk with ⟨v, rfl⟩ | ⟨ℓc, αc₀, αc, τc_0, τc, wc, rfl⟩
      · obtain ⟨c', hcand⟩ := Env.actWrapIdxCoreW_m556A hwf hhw hget hQ hrK hs hc hls₁ hrN hsb hrb
          hnd
          (fun hwC Α'' hf Α => by
            simp only [Value.toBC] at hwC hf ⊢
            exact BC.Forgettable.box_anyIndex_m476A hD hwC hf Α)
          hfN hJ hreb
        exact .inl ⟨Rb, .deref :: Rr', _, c', hRb, hcand⟩
      · exact absurd ⟨Rb, .deref :: Rr' ++ U, Pb, ℓc, αc₀, αc, τc_0, τc, wc, by rw [hRb]; simp,
          hsb, hrb⟩ hno
  · rcases hsr.firstDeref_m476A with hnd | ⟨Rb, Rr', Pb, Pr', d, rfl, -, hnd, hsb, hrb, hdk⟩
    · exfalso
      obtain ⟨Α'', hfu⟩ := (hsr.read_toBC hru).forgettableND_m476A hD hnd hwN hfN
      have hwu := (hsr.read_toBC hru).wellFormed hwN
      rw [Value.toBC_resLoanTrue_m515I] at hfu hwu
      obtain ⟨b', rfl, hb'⟩ := Env.actResLive_m556A hwf hget hQ hrK hs hc
        (Value.LoanSpineAlong.append_m518B R₁ hls₁ hrN hsr.loanSpine) (hrN.append hru)
      exact BC.resLoan_not_forg_out_m515I hD hwu (BC.LftLive.not_dead_m518B hb') hfu
    · rcases hdk with ⟨v, rfl⟩ | ⟨ℓc, αc₀, αc, τc_0, τc, wc, rfl⟩
      · obtain ⟨c', hcand⟩ := Env.actWrapIdxCoreW_m556A hwf hhw hget hQ hrK hs hc hls₁ hrN hsb hrb
          hnd
          (fun hwC Α'' hf Α => by
            simp only [Value.toBC] at hwC hf ⊢
            exact BC.Forgettable.box_anyIndex_m476A hD hwC hf Α)
          hfN hJ hreb
        exact .inl ⟨Rb, .deref :: Rr' ++ .loan :: Rrest, _, c', by simp, hcand⟩
      · exact absurd ⟨Rb, .deref :: Rr' ++ .loan :: Rrest ++ U, Pb, ℓc, αc₀, αc, τc_0, τc, wc,
          by simp, hsb, hrb⟩ hno

/-- **DR-RUN-P from a loan-spine reach point** (round m582A; `fold_pass_drRunA_m576A` with the
    segment from the GOOD activated node `u` to the first stale level `X` a LOAN SPINE — live
    reservations crossed — the descent's target `t` naming lifetimes of `τ_s` and the rebuild by
    `Write`, as RES-DESC delivers them): `X` heads a DR-RUN chain with its datum ⇒ a pass step
    (`openMbCount ↓`, `rlTrueCount =`), or the leftover `Env.DrRunLeft_m571A`. -/
theorem fold_pass_drRunAR_m582A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs)
    {Q S T' : PathElems} {e : PathElem} {u c X : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: (S ++ e :: T')) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hls : c.LoanSpineAlong false S) (hrX : Read c S X)
    {t : BC.Ty} {Α' : BC.LftSet} (hTl : t.lifetimes ⊆ τ_s.lifetimes)
    (hreb : ∀ N' c', Write c S N' c' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' N'.toBC t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) c'.toBC τ_s) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount) ∨
      Env.DrRunLeft_m571A D Δ Γ₀ Ω root π_b Q c S X (e :: T') ℓ α₀ τ_p_0 τ_p w t Α' := by
  by_cases hL : Env.DrRunLeft_m571A D Δ Γ₀ Ω root π_b Q c S X (e :: T') ℓ α₀ τ_p_0 τ_p w t Α'
  · exact .inr hL
  refine .inl ?_
  simp only [Env.DrRunLeft_m571A, not_or, not_and, not_exists, not_not] at hL
  obtain ⟨hdat, hact⟩ := hL
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: (S ++ e :: T')) (hπ ▸ hpa)
  have hwfu := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q hpQ)
  have hwfX := Value.WellFormed.read_at_spine hrX (Value.actStored_wellFormed hs hc hwfu)
    (Value.LoanSpineAlong.foldedSpine S hls)
  have hrXM : Read X (e :: T') (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have hrr' := hrr
    rw [hπ] at hrr'
    obtain ⟨y, hy, hyr⟩ := hrr'.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    rw [hc] at hc₁
    cases hc₁
    obtain ⟨z, hz, hzr⟩ := hcr.split
    cases Read.det hz hrX
    exact hzr
  obtain ⟨cX, hcX, -⟩ := Read.cons_iff.mp hrXM
  have he : e = .loan := by
    cases X with
    | activatedResBorrow =>
        cases e with
        | loan => rfl
        | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hcX
    | activatedResLoan =>
        cases e with
        | loan => rfl
        | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hcX
    | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
      | ifThenElse => exact absurd hact (by simp [Value.IsActivatedReserved])
  subst he
  obtain ⟨P₀, uM, Α'', r, PM, CM, hch, hut, htwf, htv, htl, hcont⟩ := hdat hact T' a rfl hrr
  obtain ⟨⟨rX, τmp, τmc, rfl⟩, hu, ⟨σX, hsX⟩, ⟨Α₁, hf⟩⟩ := hch.shape_m571A
  have hcompwf := (Value.comp_facts_m571A hsX hcX hwfX).1
  have huwf := hu.wellFormed hcompwf
  have hrdead : BC.LftDead (Env.hctx Γ₀ Ω) r := by
    refine Env.drDead_m576A hτok (fun y hy => hTl (htl hy)) ?_
    rcases BC.SubtypeTF.mbTgt_le_m571A hut with hle₂ | hd₂
    · rcases hch.region_m571A rX τmp τmc rfl with hle₁ | hd₁
      · exact .inl (hle₂.trans hle₁)
      · exact .inr (BC.LftDead.of_le_m556A hle₂ hd₁)
    · exact .inr hd₂
  have hcomp : BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
      (.mutBorrow (BC.LftVar.ofOpt r) PM CM) := BC.SubtypeM.toCompat hD hut.toSubtype huwf
  have hPC : BC.Compat D PM CM := (BC.Ty.WellFormed.mutBorrow_iff.mp htwf).1
  have hstepAny : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α
      (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) := fun Α =>
    BC.SubtypeTF.drStep_m571A hrdead (BC.Forgettable.mbAny_m571A hD huwf hf Α false) hPC hcomp
  obtain ⟨τ', hrep⟩ := hu.replace_exists (.mutBorrow (BC.LftVar.ofOpt r) PM CM)
  obtain ⟨hτ'wf, hcc⟩ := hrep.wf hcompwf htwf hcomp
  have hrAllX : Read root (Q ++ .loan :: S) X := hrK.append (Read.cons_iff.mpr ⟨c, hc, hrX⟩)
  have hcompv := Value.comp_valid_m571A hsX
    ((hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAllX)
  have hπX : π_b.projs = (Q ++ .loan :: S) ++ .loan :: T' := by
    rw [hπ]
    simp
  obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrX₁, hK₁, hαX⟩ :=
    fold_pass_drStepA_m576A hinv hdvp hcur hget hrr hpa hπX (List.cons_ne_nil _ _) hrK hs hc
      hls hrX hsX hcX (hrep.subAny hcompwf hstepAny) hτ'wf hcc (hrep.validLifetimes hcompv htv)
      fun c' hwP => (hreb _ _ hwP (hcont τ' hrep)).toSubtype
  obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ :=
    fold_pass_drAfter_m576A (A := A) hrdead htwf htv hch hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁
      hpa₁ hK₁ hπX hrX₁ hαX hcompwf hcomp hrep
  exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩

/-- Proof-only (round m582A): **what is left of DR-RUN-P's top segment through reservations** — the
    stale activated node `X` at the loan spine `S` of the content `c` of the GOOD activated node `u`
    read at `Q` (stored type `τ_s`), `M` in `X`'s content:
    * (DR) RES-DESC reaches `X` (target `t` naming lifetimes of `τ_s`, index `Α'`) and m571A's
      leftover `Env.DrRunLeft_m571A` holds there (no DR-RUN datum: in particular a live reservation,
      a fold, or `M` itself between two LOWER levels, a one-sided / non-congruent stored typing, …);
    * (S1X) a Subtype-Bot / Dead-Right node judgement at a node `N` of a prefix of `S` whose segment to
      `X` is an `SLPathFP` path with no box, and no mutable borrow on `N`'s `SLPathFP` continuation
      towards `M` (the wrap of the activated node `X` itself is not stated). -/
def Env.ActResDRLeft_m582A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) : Prop :=
  ∃ (Q S PX : PathElems) (u c X : Value) (τ_s : BC.Ty),
    π.projs = Q ++ .loan :: (S ++ .loan :: PX) ∧ Read root Q u ∧ root.PinAlong Q ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧ c.LoanSpineAlong false S ∧ Read c S X ∧
    ((∃ (t : BC.Ty) (Α' : BC.LftSet) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        t.lifetimes ⊆ τ_s.lifetimes ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' X.toBC t ∧
        Env.DrRunLeft_m571A D Δ Γ Ω root π Q c S X (.loan :: PX) ℓ α₀ τ_p_0 τ_p w t Α') ∨
      ∃ (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet) (P₂ : BC.PathElems),
        S = R₁ ++ R₂ ∧ Read c R₁ N ∧
        BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t ∧
        ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
        N.SLPathFP R₂ P₂ ∧ BC.PathElem.deref ∉ P₂ ∧
        ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
          (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
          R₂ ++ .loan :: PX = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧
          Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc))

/-- **DR-RUN-P's top segment through live reservations** (round m582A; the A4 leftover "live
    `RL(true)` between levels" of `reports/bc3-wA-m578.md`, its TOP part): the current-frame subject
    `M` (view `a`) in the content of the activated node `X`, `X` at the LOAN SPINE `S` (live
    reservations crossed) of the content `c` of the GOOD activated node `u` read at `Q` (no lifetime of
    `τ_s` `NormBad` for `a`). RES-DESC of `c ≤ τ_s` along `S` (`Value.resDesc_m515I`):
    * a node judgement at a prefix: WRAP-V / an (R) candidate (`Env.actNodeJCandW_m556A`), or
      WRAP-BOX (`Env.actWrapBoxCandW_m582A`) — else (S1X);
    * X2 at a crossed reservation: ACT-LIFT (`fold_pass_actSlr_m514B`, `rlTrueCount ↓`);
    * `X` reached: DR-RUN-P (`fold_pass_drRunAR_m582A`; `openMbCount ↓`) or (DR).
    The leftovers are `Env.ActResDRLeft_m582A`. -/
theorem fold_pass_actResDR_m582A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs)
    {Q S PX : PathElems} {u c X : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: (S ++ .loan :: PX)) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hls : c.LoanSpineAlong false S) (hrX : Read c S X)
    (hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
      Env.ActResDRLeft_m582A D Δ Γ₀ Ω root π_b := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: (S ++ .loan :: PX)) (hπ ▸ hpa)
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  set Γh := Env.hctx Γ₀ Ω with hΓh
  set Α₀ := Value.alphaAt Γh ∅ root Q with hΑ₀
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hfty : τ_s.WellFormed D Δ.toBC := Value.actStored_tyWf_m473A hs hwfu
  have hcwf : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hty : BC.Subtype D Δ.toBC Γh Α₀ c.toBC τ_s := Value.actStored_hasType_m556A hs hc hwfu
  rcases Value.resDesc_m515I hD _ S (Nat.lt_succ_self _) c _ Α₀ τ_s hls hwfc.variantsGuarded_m638 hrX hcwf
      (hty.toTransFree hD hcwf) with
    ⟨N, t, Β, hrN, hsX, -, hTl, -, hr⟩ |
    ⟨R₁, R₂, N, t, Β, hRe, hrN, hj, hDt, hTl, -, hr⟩ |
    ⟨P₁, P₂, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, t, Β, hRe, hrRL, hx2, -, -, -, hr⟩
  · /- `X` reached: DR-RUN-P -/
    cases Read.det hrN hrX
    rcases fold_pass_drRunAR_m582A hinv hdvp hcur hget hrr hpa hπ hrK hs hc hτok hls hrX hTl hr with
      ⟨Ω_n, hstep, hrl, hlt⟩ | hL
    · exact .inl ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · exact .inr ⟨Q, S, PX, u, c, X, τ_s, hπ, hrK, hpQ, hs, hc, hls, hrX,
        .inl ⟨t, Β, ℓ, α₀, τ_p_0, τ_p, w, hTl, hsX, hL⟩⟩
  · /- a node judgement at a prefix of `S` -/
    have hls' := hls
    rw [hRe] at hls'
    have hls₁ : c.LoanSpineAlong false R₁ := Value.LoanSpineAlong.prefix_m518B hls'
    have hπ₁ : π_b.projs = Q ++ .loan :: (R₁ ++ (R₂ ++ .loan :: PX)) := by
      rw [hπ, hRe, List.append_assoc]
    rcases Env.actNodeJCandW_m556A (R₂ := R₂ ++ .loan :: PX) hwf hhw hget hQs hrK hs hc hls₁ hrN
        (fun _ _ _ => hTl) (fun _ => hDt.1 hD hfty) hj hr with
      hfwv | ⟨Rm, R₃, C, c', hR₂, hcand⟩ | ⟨hsh, hno⟩
    · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_wrapVAnyCand_m435A hinv hdvp hcur hget hrr hpa
        (by rw [hπ₁]; exact hfwv)
      exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ₁ hrK
        hc ⟨R₁ ++ Rm, R₃, τ_s, C, C.toBC, c', by rw [hR₂, List.append_assoc], hs, hcand⟩
      exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · have hls₂ : N.LoanSpineAlong false R₂ := Value.LoanSpineAlong.suffix_m518B R₁ hls' hrN
      rcases Env.actWrapBoxCandW_m582A (U := .loan :: PX) hwf hhw hget hQs hrK hs hc hls₁ hrN hls₂
          hj hsh hr hno with ⟨Rm, R₃, C, c', hR₂, hcand⟩ | ⟨P₂', hsp, hnd⟩
      · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ₁
          hrK hc ⟨R₁ ++ Rm, R₃ ++ .loan :: PX, τ_s, C, C.toBC, c', by rw [hR₂]; simp, hs, hcand⟩
        exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · exact .inr ⟨Q, S, PX, u, c, X, τ_s, hπ, hrK, hpQ, hs, hc, hls, hrX,
          .inr ⟨R₁, R₂, N, t, Β, P₂', hRe, hrN, hj, hsh, hsp, hnd, hno⟩⟩
  · /- X2 at a crossed reservation: ACT-LIFT -/
    have hls₁ : c.LoanSpineAlong false P₁ := by
      have h := hls
      rw [hRe] at h
      exact Value.LoanSpineAlong.prefix_m518B h
    obtain ⟨e, t', -, -, hcore, hce, hg, hcont, -, hcl⟩ := hx2
    obtain ⟨Ω', hstep, hrl⟩ := fold_pass_actSlr_m514B hinv hdvp ⟨π_b.pos, x, root, Q, u, c, τ_s,
      P₁, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, Β, e, t', hcur, hget, hQs, hrK, hs, hc, hls₁,
      hrRL, hcore, hce, hg, hcont, fun n' c' hw hn' => (hr n' c' hw (hcl _ hn')).toSubtype⟩
    exact .inl ⟨Ω', hstep, .inl hrl⟩

end BorrowCheck.LLBCA

end
