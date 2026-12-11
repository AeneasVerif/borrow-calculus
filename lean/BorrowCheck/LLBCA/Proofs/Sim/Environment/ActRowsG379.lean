module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActRows375
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidDropA363

@[expose] public section

/-! # V1-R4: one in-content row for every activated site, an ARB inside an ARL included
(round m379B)

Proof-only. Round m375B's in-content rows (`ActRows375.lean`) lift a node-level decrease to the
root by `Write.sig7Lt_arl_m375B` (an ARL site) or `Write.sig7Lt_lift_m375B` (an ARB site crossing
no wrapper: `Env.arbContentRow_m375B` asks `root.NoWrapAlong_m72D Q`, so an ARB nested in an ARL's
content was open). Here a single lift serves every activated site on a folded spine, whatever
lies above it:

* `Write.openNodesP_le_m379B`, `Write.openNodes_le_m379B`: a write of a node with a count not
  above the old one does not raise the root's count, at ANY path (below a wrapper both sides
  count `0`; round m92C's / m76D's equality lemmas with `≤`);
* `Value.ActLt_m379B`: the node-level decrease the rows produce — `openMbCount` lowered, or kept
  with `rlTrueCount` lowered, or both kept with `openNodesP` / `openNodes` not raised and
  `(foldedCnt, visShr, openNodesA)` lowered lexicographically;
* **`Write.sig7Lt_of_actLt_m379B`**: along any folded spine, `Value.ActLt_m379B` of the written
  node gives V1's node-level order of the root (the first two and the last three counts are
  additive along a folded spine; the middle two are monotone);
* **`Env.actRow_m379B`**: the generic in-content row at ANY activated site (ARL or ARB, visible,
  in a fold field, or inside another activated node's content): a node change at a loan-spine
  path of the content with `rewriteAt`'s riders, the leaf, the new node's well-formedness and
  validity, the content re-check against the site's target, and `Value.ActLt_m379B` — one REAL
  step of class `toBCRewrite` lowering V1's 7-key. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## Monotone count-under-write for the two wrapper counts -/

/-- **A write of a node with a count not above the old one does not raise round m79C's count**,
    at any path. -/
theorem Write.openNodesP_le_m379B {w w' nv : Value} {P : PathElems} (hw : Write w P nv w') :
    ∀ {old : Value}, Read w P old → nv.openNodesP_m79C ≤ old.openNodesP_m79C →
      w'.openNodesP_m79C ≤ w.openNodesP_m79C := by
  induction hw with
  | base hP hout =>
      intro old hr he
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      exact he
  | virtualMutLoan hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.openNodesP_m79C, le_refl]
  | activatedResLoan hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.openNodesP_m79C, le_refl]
  | bot hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.openNodesP_m79C, le_refl]
  | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih
  | resLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc he
      simp only [Value.openNodesP_m79C]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc he
      have hs := Values.openNodesP_set_m79C (x := v_i') hi
      simp only [Value.openNodesP_m79C]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc he
      have hs := Values.openNodesP_set_m79C (x := υ') hf
      simp only [Value.openNodesP_m79C]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc he
      have hs := Values.openNodesP_set_m79C (x := υ') hf
      simp only [Value.openNodesP_m79C]
      omega

/-- **A write of a node with a count not above the old one does not raise round m72D's count**,
    at any path. -/
theorem Write.openNodes_le_m379B {w w' nv : Value} {P : PathElems} (hw : Write w P nv w') :
    ∀ {old : Value}, Read w P old → nv.openNodes_m72D ≤ old.openNodes_m72D →
      w'.openNodes_m72D ≤ w.openNodes_m72D := by
  induction hw with
  | base hP hout =>
      intro old hr heq
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      exact heq
  | virtualMutLoan hv hP hout _ _ | activatedResLoan hv hP hout _ _ =>
      intro _ _ _
      subst hv hP hout
      simp [Value.openNodes_m72D]
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih
  | resLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih
  | bot hv hP hout _ ih | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih =>
      intro old hr heq
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc heq
      simp only [Value.openNodes_m72D]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr heq
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc heq
      have hs := Values.openNodes_set_m72D (x := v_i') hi
      simp only [Value.openNodes_m72D]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr heq
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc heq
      have hs := Values.openNodes_set_m72D (x := υ') hf
      simp only [Value.openNodes_m72D]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr heq
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc heq
      have hs := Values.openNodes_set_m72D (x := υ') hf
      simp only [Value.openNodes_m72D]
      omega

/-! ## The node-level decrease of the in-content rows, and its lift -/

/-- Proof-only (round m379B): **the node-level decrease of an in-content row**: fewer open mutable
    borrows; or as many and fewer live reservations; or both kept, round m79C's and m72D's counts
    not raised, and `(foldedCnt, visShr, openNodesA)` lowered lexicographically. -/
def Value.ActLt_m379B (u N : Value) : Prop :=
  u.openMbCount < N.openMbCount ∨
    (u.openMbCount = N.openMbCount ∧ (u.rlTrueCount < N.rlTrueCount ∨
      (u.rlTrueCount = N.rlTrueCount ∧ u.openNodesP_m79C ≤ N.openNodesP_m79C ∧
        u.openNodes_m72D ≤ N.openNodes_m72D ∧
        (u.foldedCnt_m81D < N.foldedCnt_m81D ∨ (u.foldedCnt_m81D = N.foldedCnt_m81D ∧
          (u.visShr_m81D < N.visShr_m81D ∨ (u.visShr_m81D = N.visShr_m81D ∧
            u.openNodesA_m363I < N.openNodesA_m363I)))))))

/-- **The in-content decrease lifts to the root along any folded spine** (an activated node, or
    any other wrapper, above the written node included): V1's node-level order of the root. -/
theorem Write.sig7Lt_of_actLt_m379B {w w' nv old : Value} {P : PathElems} (hw : Write w P nv w')
    (hr : Read w P old) (hsp : w.FoldedSpineAlong P) (hlt : Value.ActLt_m379B nv old) :
    Value.sig7Lt_m375B w' w := by
  have e1 := hw.openMbCount_add hr hsp.var_bot_not_mem.2 hsp.noVmlAlong_m375B
  have e2 := hw.rlTrueCount_add hr
  have e5 := hw.foldedCnt_add_m81D hr
  have e6 := hw.visShr_add_m81D hr
  have e7 := hw.openNodesA_add_m375B hr hsp
  rw [Value.sig7Lt_m375B.iff]
  rcases hlt with h | ⟨h1, h | ⟨h2, h3, h4, h⟩⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega, .inl (by omega)⟩
  · have l3 := hw.openNodesP_le_m379B hr h3
    have l4 := hw.openNodes_le_m379B hr h4
    refine .inr ⟨by omega, .inr ⟨by omega, ?_⟩⟩
    rcases Nat.lt_or_eq_of_le l3 with l3 | l3
    · exact .inl l3
    · refine .inr ⟨l3, ?_⟩
      rcases Nat.lt_or_eq_of_le l4 with l4 | l4
      · exact .inl l4
      · refine .inr ⟨l4, ?_⟩
        rcases h with h | ⟨h5, h | ⟨h6, h⟩⟩
        · exact .inl (by omega)
        · exact .inr ⟨by omega, .inl (by omega)⟩
        · exact .inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩

/-! ## The generic in-content row at any activated site -/

/-- **The generic in-content row at any activated site** (proved): an activated node `N` (ARL or
    ARB, `Value.ActSite_m363I N c τt`) read at the folded-spine path `Q` of a current-frame named
    binding — visible, in a fold field, or inside the content of another activated node —, a
    node change `N₀ ↦ u₀` at a loan-spine path `P` of its content with `rewriteAt`'s riders at the
    node, the node-level leaf at the content's index and `Ω.loanSet`, the new node well formed and
    valid there, every content written this way re-checked against the site's target `τt` at the
    node's index, and the node-level decrease `Value.ActLt_m379B u₀ N₀`: one REAL step of class
    `toBCRewrite` lowering V1's 7-key. Round m493B: the new node keeping R10.3 (`hu₀`) gives the
    step's R10.3 data (the activated node's view is its header: `Env.viewKeptFF_arl_m493B`). -/
theorem Env.actRow_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q P : PathElems} {N c N₀ u₀ : Value} {τt : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrA : Read root Q N) (hN : Value.ActSite_m363I N c τt)
    (hP : c.LoanSpineAlong false P) (hrN : Read c P N₀)
    (hleaf : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Ω.loanSet N₀ u₀)
    (hxwf : u₀.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P))
    (hxal : u₀.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx},
      (N₀.AnchorsDead Γa → u₀.AnchorsDead Γa) ∧ (N₀.AnchorsContained Γa → u₀.AnchorsContained Γa))
    (hkept : N₀.ResKept u₀) (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N₀ u₀)
    (hre : ∀ c', Write c P u₀ c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τt)
    (hlt : Value.ActLt_m379B u₀ N₀)
    (hu₀ : N₀.FFAR D Δ (Env.hctx Γ Ω) → u₀.FFAR D Δ (Env.hctx Γ Ω)) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  obtain ⟨c', hwP⟩ := read_write_exists hrN u₀
  have hcP : c.FoldedSpineAlong P := hP.foldedSpine P
  rcases hN with ⟨α, τp, τc, β, τf, rfl, rfl⟩ | ⟨α, τp, β, τf, rfl, rfl⟩
  · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewrite_m363I hs.1 hcur hget hQ hrA hP hrN hwP
      hleaf hxwf hxal (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre c' hwP)
    have hwAll : Write root (Q ++ .loan :: P) u₀ out :=
      Write.append hrA (.activatedResLoan rfl rfl rfl hwP) hwA
    have hrAll : Read root (Q ++ .loan :: P) N₀ :=
      hrA.append (Read.cons_iff.mpr ⟨c, by simp [Value.childAt], hrN⟩)
    have hspAll : root.FoldedSpineAlong (Q ++ .loan :: P) :=
      (Value.FoldedSpineAlong.append_iff_tuD hrA).mpr ⟨hQ, by simpa [Value.FoldedSpineAlong] using hcP⟩
    exact ⟨Ω.update i out, .single (.toBCRewrite hstep hanc hkept hmb
        fun _ => Env.viewKeptFF_arl_m493B hget hrA hwA hP hrN hwP hu₀),
      Env.realLtA_update_lt_m375B hget (hwAll.sig7Lt_of_actLt_m379B hrAll hspAll hlt)⟩
  · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewriteB_m375B hs.1 hcur hget hQ hrA hP hrN hwP
      hleaf hxwf hxal (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre c' hwP)
    have hwAll : Write root (Q ++ .loan :: P) u₀ out :=
      Write.append hrA (.activatedResBorrow rfl rfl rfl hwP) hwA
    have hrAll : Read root (Q ++ .loan :: P) N₀ :=
      hrA.append (Read.cons_iff.mpr ⟨c, by simp [Value.childAt], hrN⟩)
    have hspAll : root.FoldedSpineAlong (Q ++ .loan :: P) :=
      (Value.FoldedSpineAlong.append_iff_tuD hrA).mpr ⟨hQ, by simpa [Value.FoldedSpineAlong] using hcP⟩
    exact ⟨Ω.update i out, .single (.toBCRewrite hstep hanc hkept hmb
        fun _ => Env.viewKeptFF_arb_m493B hget hrA hwA hP hrN hwP hu₀),
      Env.realLtA_update_lt_m375B hget (hwAll.sig7Lt_of_actLt_m379B hrAll hspAll hlt)⟩

end BorrowCheck.LLBCA

end
