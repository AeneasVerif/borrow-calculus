module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepFks

@[expose] public section

/-! # F‴ₕ across the REAL step classes (round m119D, port G3)

Proof-only (`reports/bc3-wD-m119.md`; G3 of `reports/bc3-wD-m114.md`). Since round m114D the
conjunct of `Env.SimInvariant` is F‴ₕ (`Env.FksViewHidUnprot_m112D`), and so is the field of the EC
copy `Env.SimInvariantEC_m68D`. This file proves that every REAL step keeps it, **with no residue**
for the wrap and same-children classes:

* `Env.FksViewHidUnprot_m112D.rewrite_m119D`: F‴ₕ across a rewrite of a node of a named binding
  at a folded-spine position `π` that is not visible. A subject of the target is (i) the source's
  own borrow (other bindings, positions off `π`), (ii) a **strict ancestor** of the rewritten node
  (its content may have changed: round m77B's residue `Env.FksVAChanged_m77B`): it lies on the
  folded spine, so its position is pinnable (`Value.FoldedSpineAlong.blocker_ownHidden_m112D`;
  the only blockers on a folded spine are folds hiding the chain, which F‴ₕ exempts, and a
  constructed ADT hides nothing) and `hidden_pinned` (2) makes its initial lifetime protected:
  it is not a subject — the argument of `Env.FksVAChangedUnprot_m112D.of_pinnable`, used here
  directly; (iii) a borrow of the new node: by the value-level rider `Value.MbFoldBack_m119D` it
  is a borrow of the old node, same content, and the folds hiding a chain above it are kept.
* the rider for a wrap with one child (`Value.MbFoldBack_m119D.wrap`: DEAD-RIGHT-F, ARL-WRAP,
  WRAP-V-F, the `⊥` wrap, the materialization of a shared loan — round m109's rider R1: the
  inserted `.loan` step is a wrap with one child) and for a rewrite keeping the children
  (`Value.MbFoldBack_m119D.same`: D-RES, nested retarget, nested unfold);
* per class: `Env.FoldDeadRightStep.fksViewHid_m119D`, `Env.FoldArlWrapStep.fksViewHid_m119D`,
  `Env.FoldResFlipStep.fksViewHid_m119D`, `Env.FoldWrapVStepEC_m72D.fksViewHid_m119D`,
  `Env.FoldWrapVStepM.fksViewHid_m119D`, `Env.FoldFieldRewrite.fksViewHid_m119D`,
  `Env.FoldFieldRewriteAt_m109C.fksViewHid_m119D` (the two rewrites: given the rider).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The blockers of pinning on a folded spine -/

/-- **A value that blocks pinning and is crossed by a folded spine has an own hidden lifetime
    among `H`** (round m112D): the nodes a folded spine goes through (boxes, tuples, mutable
    borrows, ADT fields, fake, shared, reserved and activated loans, activated borrows,
    conditionals) are none of the unconditional blockers of `Value.PinBlocks` (bottoms, dead,
    pinned and cyclic borrows, cyclic reserved loans, virtual loans, reserved loans that are no
    longer reserved). In particular the content of an activated reserved borrow does not block. -/
theorem Value.FoldedSpineAlong.pinBlocks_fold_m112D {H : Lifetime → Prop} {w : Value}
    {e : PathElem} {P : PathElems} (h : w.FoldedSpineAlong (e :: P)) (hb : w.PinBlocks H) :
    ∃ η ∈ w.ownHidden, H η := by
  cases w with
  | box => exact hb
  | mutBorrow => exact hb
  | tuple => exact hb
  | adt => exact hb
  | fakeMutLoan => exact hb
  | shrLoan => exact hb
  | activatedResLoan => exact hb
  | activatedResBorrow => exact hb
  | ifThenElse => exact hb
  | resLoan res =>
      cases res with
      | true => exact hb
      | false => simp [Value.FoldedSpineAlong] at h
  | _ => simp [Value.FoldedSpineAlong] at h

/-- **On a folded spine the only blockers of pinning are the values with an own hidden lifetime
    among `H`** (round m112D; for `H = {α₀} ∪ chain(α₀)`: the folds hiding the chain of `α₀`,
    whose fields are exempt from the view clause). So a live mutable borrow strictly above a node
    rewritten by a realization step (`Env.FoldFieldRewrite`: a folded spine, then a loan spine,
    `Value.LoanSpineAlong.foldedSpine`) is at a pinnable position or inside a value hiding its
    chain — also when the spine crosses activated contents. -/
theorem Value.FoldedSpineAlong.blocker_ownHidden_m112D {H : Lifetime → Prop} {v w : Value}
    {P₁ P₂ : PathElems} {e : PathElem} (h : v.FoldedSpineAlong (P₁ ++ e :: P₂))
    (hr : Read v P₁ w) (hb : w.PinBlocks H) : ∃ η ∈ w.ownHidden, H η :=
  (Value.FoldedSpineAlong.suffix_m68D h hr).pinBlocks_fold_m112D hb

/- The rider `Value.MbFoldBack_m119D` and its producers `.wrap` / `.same` are in
   `HidingShapesRider119.lean` (upstream of the step classes, whose rewrite constructors carry
   it). -/

/-- A fold hiding a chain above a position of the old node's subtree is kept, at the matching
    position of the new node (`Value.MbFoldBack_m119D`'s second half for the folds inside the old
    node, `Write.fold_fwd_strictPrefix_m77B` for those above it). -/
theorem Value.InsideFoldedHidingIn.back_ext_m119D {root out N u : Value} {π : PathElems}
    {α₀ : Lifetime} {ch : Finset Lifetime} (hW : Write root π u out) (hr : Read root π N)
    {R R' : PathElems} (hb : N.InsideFoldedHidingIn α₀ ch R' → u.InsideFoldedHidingIn α₀ ch R)
    (h : root.InsideFoldedHidingIn α₀ ch (π ++ R')) :
    out.InsideFoldedHidingIn α₀ ch (π ++ R) := by
  obtain ⟨Q_f, e, S', T₀, n, αs, τs, υs, ηs, ζ, φ, hP, hrf, hη⟩ := h
  have hrn : Read out π u := hW.readback
  have key : ∀ a', Q_f = π ++ a' → R' = a' ++ e :: S' →
      out.InsideFoldedHidingIn α₀ ch (π ++ R) := by
    intro a' hQf hR
    subst hQf hR
    obtain ⟨m, hm, hma⟩ := Read.split hrf
    rw [Read.det hm hr] at hma
    obtain ⟨Q₂, e₂, S₂, T₂, n₂, αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, hR2, hr2, hη2⟩ :=
      hb ⟨a', e, S', T₀, n, αs, τs, υs, ηs, ζ, φ, rfl, hma, hη⟩
    exact ⟨π ++ Q₂, e₂, S₂, T₂, n₂, αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, by rw [hR2]; simp,
      hrn.append hr2, hη2⟩
  rcases List.append_eq_append_iff.mp hP with ⟨a', hQf, hrest⟩ | ⟨c', hQ, hrest⟩
  · exact key a' hQf hrest
  · cases c' with
    | nil => exact key [] (by simpa using hQ.symm) (by simpa using hrest.symm)
    | cons e' c'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        have hQf : ∀ U, Q_f ≠ π ++ U := fun U hU => by
          have := congrArg List.length (hQ.trans (congrArg (· ++ e :: c'') hU))
          simp at this
        obtain ⟨vs', hr'⟩ := hW.fold_fwd_strictPrefix_m77B hr hQf hrf
        exact ⟨Q_f, e, c'' ++ R, T₀, n, αs, τs, vs', ηs, ζ, φ, by rw [hQ]; simp, hr', hη⟩

/-! ## F‴ₕ across a node rewrite on a folded spine -/

/-- **F‴ₕ across a rewrite of a node of a named binding at a folded-spine position that is not
    visible**, keeping the hidden lifetimes and the anchor pairs (round m119D; no residue): the
    borrows off the rewritten subtree are the source's; a strict ancestor of the rewritten node
    is at a pinnable position (the only blockers on a folded spine are folds hiding the chain,
    and `hcons`: constructed ADTs hide nothing), so `hidden_pinned` (2) protects its initial
    lifetime and it is no subject (round m112D's `Env.FksVAChangedUnprot_m112D.of_pinnable`,
    used directly); a borrow of the new node is the old node's, with the same content
    (`Value.MbFoldBack_m119D`). -/
theorem Env.FksViewHidUnprot_m112D.rewrite_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out N u : Value} {π : PathElems}
    (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hp2 : Env.HiddenPinned2 Γ Ω)
    (hcons : ∀ P T n αs τs vs ηs ζ φ, Read root P (.adt T n true αs τs vs ηs ζ φ) → ηs = [])
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hsp : root.FoldedSpineAlong π) (hnv : ¬ root.VisibleAlong π)
    (hr : Read root π N) (hW : Write root π u out)
    (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) := by
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hH hA
  have hC : Env.chain (Ω.update i out) = Env.chain Ω :=
    funext fun a => Env.chain_congr_perm hH hA a
  have hPr : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hgeti : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [hbind, List.getElem?_set_self hlt]
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hrd hvis hh hnp ha hf
  rw [hPr] at hnp
  rw [hK]
  have hhl : α₀ ∈ Ω.hidden := (hH α₀).mp (List.mem_toFinset.mp hh)
  have hh₀ : α₀ ∈ Ω.hidden.toFinset := List.mem_toFinset.mpr hhl
  /- a fold of the new binding hiding the chain gives the target's exemption -/
  have hfi : ∀ {S' : PathElems}, out.InsideFoldedHidingIn α₀ (Env.chain Ω α₀) S' →
      (Ω.update i out).InsideFoldedHidingChain ⟨i, S'⟩ α₀ := fun hin =>
    Env.insideFoldedHidingChain_iff_value.mpr ⟨_, out, hgeti, by rw [hC]; exact hin⟩
  /- a fold of the old binding hiding the chain -/
  have hfo : ∀ {S' : PathElems}, Ω.InsideFoldedHidingChain ⟨i, S'⟩ α₀ →
      root.InsideFoldedHidingIn α₀ (Env.chain Ω α₀) S' := fun hi => by
    obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
    have hb₀' : Ω.bindings[i]? = some (b₀, v₀) := hb₀
    rw [hget] at hb₀'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₀')
    exact hin
  obtain ⟨k, S⟩ := π_b
  obtain ⟨b', u', hb', hrd'⟩ := EnvRead.iff_bindings.mp hrd
  by_cases hki : k = i
  · subst hki
    have hb'' : (Ω.update k out).bindings[k]? = some (b', u') := hb'
    rw [hgeti] at hb''
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb'')
    have hrd'' : Read out S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := hrd'
    by_cases hS : ∀ T, S ≠ π ++ T
    · obtain ⟨r, hrd0, hrel⟩ := hW.read_back_nonext hr hS hrd''
      have hnf₀ : ¬ Ω.InsideFoldedHidingChain ⟨k, S⟩ α₀ := fun hi =>
        hf (hfi ((hfo hi).nonext_m77B hW hr hS))
      rcases hrel with hrr | ⟨T, hπ, hwr, -⟩
      · subst hrr
        refine h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨_, root, hget, hrd0⟩)
          ?_ hh₀ hnp ha hnf₀
        rintro ⟨y, v, hv, hvv⟩
        have hv' : Ω.bindings[k]? = some (.named y, v) := hv
        rw [hget] at hv'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
        exact hvis ⟨x, out, hgeti, (hW.visibleAlong_nonext hS).mpr hvv⟩
      · /- a strict ancestor of the rewritten node: pinnable, hence protected -/
        exfalso
        cases T with
        | nil => exact hS [] (by simpa using hπ.symm)
        | cons e T' =>
            obtain ⟨w, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwr
            have hsS : root.FoldedSpineAlong S :=
              Value.FoldedSpineAlong.prefix_m73D (B := e :: T') (by rw [← hπ]; exact hsp)
            have hpin : Ω.PinnablePath α₀ ⟨k, S⟩ := by
              refine ⟨x, root, hget, fun P₁ e₁ P₂ w₁ hS₁ hR₁ hb₁ => ?_⟩
              have hsS₁ : root.FoldedSpineAlong (P₁ ++ e₁ :: P₂) := by
                rw [← hS₁]
                exact hsS
              obtain ⟨η, hη, hHη⟩ :=
                Value.FoldedSpineAlong.blocker_ownHidden_m112D hsS₁ hR₁ hb₁
              obtain ⟨T₁, n₁, cons₁, αs₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, rfl, hη₁⟩ :=
                Value.ownHidden_mem hη
              cases cons₁ with
              | true =>
                  rw [hcons P₁ T₁ n₁ αs₁ τs₁ vs₁ ηs₁ ζ₁ φ₁ hR₁] at hη₁
                  simp at hη₁
              | false =>
                  refine hnf₀ (Env.insideFoldedHidingChain_iff_value.mpr ⟨_, root, hget, ?_⟩)
                  refine ⟨P₁, e₁, P₂, T₁, n₁, αs₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, hS₁, hR₁, ?_⟩
                  rcases hHη with hα | hc
                  · exact .inl (hα ▸ hη₁)
                  · exact .inr ⟨η, hη₁, hc⟩
            exact hnp (hp2 ⟨k, S⟩ ℓ α₀ (some a) τ_p_0 τ_p w
              (EnvRead.iff_bindings.mpr ⟨_, root, hget, hrd0⟩) hpin hhl)
    · push Not at hS
      obtain ⟨T, rfl⟩ := hS
      obtain ⟨m, hm, hmT⟩ := Read.split hrd''
      rw [Read.det hm hW.readback] at hmT
      obtain ⟨R', w, hR', htr, hback⟩ := hmb.1 T ℓ α₀ a τ_p_0 τ_p w' hmT
      refine htr _ (h ⟨k, π ++ R'⟩ ℓ α₀ a τ_p_0 τ_p w
        (EnvRead.iff_bindings.mpr ⟨_, root, hget, hr.append hR'⟩) ?_ hh₀ hnp ha
        fun hi => hf (hfi ((hfo hi).back_ext_m119D hW hr (hback _))))
      rintro ⟨y, v, hv, hvv⟩
      have hv' : Ω.bindings[k]? = some (.named y, v) := hv
      rw [hget] at hv'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
      exact Value.not_visibleAlong_ext_m77B hr hnv R' hvv
  · have hne : (Ω.update i out).bindings[k]? = Ω.bindings[k]? := by
      rw [hbind, List.getElem?_set_ne (Ne.symm hki)]
    have hb'' : Ω.bindings[k]? = some (b', u') := by
      rw [← hne]
      exact hb'
    refine h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨b', u', hb'', hrd'⟩)
      (fun ⟨y, v, hv, hvv⟩ => hvis ⟨y, v, hne.trans hv, hvv⟩) hh₀ hnp ha fun hi => ?_
    obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
    refine hf (Env.insideFoldedHidingChain_iff_value.mpr ⟨b₀, v₀, ?_, ?_⟩)
    · exact (show (Ω.update i out).bindings[(⟨k, S⟩ : Path).pos]? = _ from hne).trans hb₀
    · rw [hC]
      exact hin

/-- **F‴ₕ across a rewrite of a node of a folded field** (the shape of every REAL step: a named
    current-frame binding, a folded spine `Q` to a fold, its field `k`, a loan spine `P`), from the
    EC `sim_inv` of the source: `Env.FksViewHidUnprot_m112D.rewrite_m119D` with the folded spine
    `Q ++ .field k :: P` (`Value.LoanSpineAlong.foldedSpine`). -/
theorem Env.FksViewHidUnprot_m112D.field_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems}
    {N u f' : Value} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false αs τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false αs τs (vs.set k f') ηs ζ φ) out)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N) (hwP : Write vs[k] P u f')
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors)
    (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) := by
  have hwf := hI.realState_m68D.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hsK : (Value.adt T n false αs τs vs ηs ζ φ).FoldedSpineAlong (.field k :: P) :=
    show ∃ v, vs[k]? = some v ∧ v.FoldedSpineAlong P from
      ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hsp : root.FoldedSpineAlong (Q ++ .field k :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hsK⟩
  have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
  have hp2 : Env.HiddenPinned2 Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
  exact hsrc.rewrite_m119D hp2 (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem)) hget hH
    hA hsp (Value.not_visibleAlong_foldField_m77B hrK) hrAll hwAll hmb

/-! ## Per class -/

/-- **F‴ₕ across a rewrite of a folded field** (`Env.FoldFieldRewrite`), given the rider. -/
theorem Env.FoldFieldRewrite.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hmb : Value.MbFoldBack_m119D N u) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, hQ, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  exact Env.FksViewHidUnprot_m112D.field_m119D hk hI hget hQ hrK hwK hP hrN hwP hhid hanc
    (hmb.toK_m126D _)

/-- **F‴ₕ across a rewrite at the actual loan set** (`Env.FoldFieldRewriteAt_m109C`, class
    `rewriteAt`), given the rider. -/
theorem Env.FoldFieldRewriteAt_m109C.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, hQ, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  exact Env.FksViewHidUnprot_m112D.field_m119D hk hI hget hQ hrK hwK hP hrN hwP hhid hanc hmb

/-- **F‴ₕ across DEAD-RIGHT-F** (class `dr`; no residue): a wrap at `.bot`. -/
theorem Env.FoldDeadRightStep.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldDeadRightStep D Δ Γ Ω Ω') :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, h⟩ := h
  refine h.fksViewHid_m119D hI hhid hanc
    (Value.MbFoldBack_m119D.wrap (e₀ := .bot) (fun e c => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ he => by cases he))
  cases e with
  | bot => simp [Value.childAt, eq_comm]
  | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt]

/-- **F‴ₕ across ARL-WRAP** (class `arl`; no residue): a wrap at `.loan`. -/
theorem Env.FoldArlWrapStep.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldArlWrapStep D Δ Γ Ω Ω') :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨N, α', τ_p', τ_c', β', X, h⟩ := h
  refine h.fksViewHid_m119D hI hhid hanc
    (Value.MbFoldBack_m119D.wrap (e₀ := .loan) (fun e c => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ he => by cases he))
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt]

/-- **F‴ₕ across D-RES** (class `dres`; no residue): the children are kept. -/
theorem Env.FoldResFlipStep.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldResFlipStep D Δ Γ Ω Ω') :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, h⟩ := h
  refine h.fksViewHid_m119D hI hhid hanc
    (Value.MbFoldBack_m119D.same (fun e => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he))
  cases e with
  | loan => rfl
  | var | deref | bot | cycle | field | ifThenElse => rfl

/-- **F‴ₕ across WRAP-V-F, EC form** (class `wrapEC`; no residue): a wrap at `.loan`. -/
theorem Env.FoldWrapVStepEC_m72D.fksViewHid_m119D {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldWrapVStepEC_m72D Mb D Δ Γ Ω Ω') : Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg_m72D hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨i, π, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, -,
    hget, hQ, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  refine Env.FksViewHidUnprot_m112D.field_m119D hk hI hget hQ hrK hwK hP hrN hwP hhid hanc
    (Value.MbFoldBack_m119D.toK_m126D (Value.MbFoldBack_m119D.wrap (e₀ := .loan) (fun e c => ?_)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)) _)
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt]

/-- **F‴ₕ across WRAP-V-F** (class `wrapV`; no residue). -/
theorem Env.FoldWrapVStepM.fksViewHid_m119D {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldWrapVStepM Mb D Δ Γ Ω Ω') : Env.FksViewHidUnprot_m112D D Δ Γ Ω' :=
  h.toEC_m72D.fksViewHid_m119D hI

/-! ## Variable payloads across a rewrite (round m119D, `hvar`) -/

/-- Proof-only (round m119D): **every variable node of `Ω'` is one of `Ω`** (same name and
    payload, at some position of some binding). -/
def Env.VarBack_m119D (Ω Ω' : Env) : Prop :=
  ∀ q ∈ Ω'.bindings, ∀ {P : PathElems} {name : String} {w : Value},
    Read q.2 P (.var name w) → ∃ q₀ ∈ Ω.bindings, ∃ P₀, Read q₀.2 P₀ (.var name w)

theorem Env.VarBack_m119D.refl (Ω : Env) : Env.VarBack_m119D Ω Ω :=
  by
    intro q hq P _ _ h
    exact ⟨q, hq, P, h⟩

theorem Env.VarBack_m119D.trans {Ω₁ Ω₂ Ω₃ : Env} (h₁ : Env.VarBack_m119D Ω₁ Ω₂)
    (h₂ : Env.VarBack_m119D Ω₂ Ω₃) : Env.VarBack_m119D Ω₁ Ω₃ := by
  intro q hq _ _ _ h
  obtain ⟨q₂, hq₂, P₂, h₂'⟩ := h₂ q hq h
  exact h₁ q₂ hq₂ (P := P₂) h₂'

/-- **The variable payloads stay frozen** in every base context in which those of the source
    are (the form of the hypothesis `hvar` of the realization row). -/
theorem Env.VarBack_m119D.frozen {Ω Ω' : Env} (h : Env.VarBack_m119D Ω Ω') (Γ₀ : BC.LftCtx)
    (hΩ : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ :=
  by
    intro q hq _ _ _ hr
    obtain ⟨q₀, hq₀, P₀, h₀⟩ := h q hq hr
    exact hΩ q₀ hq₀ (P := P₀) h₀

/-- A write strictly above a variable node enters it at `.var` (round m118's
    `Write.var_head`, restated here). -/
theorem Write.var_head_m119D {u n : Value} {e : PathElem} {S : PathElems} {name : String}
    {w : Value} (h : Write u (e :: S) n (.var name w)) : e = .var := by
  cases h with
  | var _ hP _ _ => injection hP
  | _ => simp_all

/-- Proof-only (round m119D): **the shape of a REAL step**: one binding updated by a write at a
    folded-spine position. -/
def Env.SpineRewrite_m119D (N u : Value) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (b : BC.Binder) (root out : Value) (π : PathElems),
    Ω.bindings[i]? = some (b, root) ∧ root.FoldedSpineAlong π ∧ Read root π N ∧
      Write root π u out ∧ Ω' = Ω.update i out

/-- A rewrite of a node of a folded field has the shape of a REAL step. -/
theorem Env.SpineRewrite_m119D.of_field {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {N u f' : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false αs τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false αs τs (vs.set k f') ηs ζ φ) out)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N) (hwP : Write vs[k] P u f') :
    Env.SpineRewrite_m119D N u Ω (Ω.update i out) := by
  have hsK : (Value.adt T n false αs τs vs ηs ζ φ).FoldedSpineAlong (.field k :: P) :=
    show ∃ v, vs[k]? = some v ∧ v.FoldedSpineAlong P from
      ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  exact ⟨i, b, root, out, Q ++ .field k :: P, hget,
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hsK⟩,
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN),
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK, rfl⟩

theorem Env.FoldFieldRewrite.spine_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω') : Env.SpineRewrite_m119D N u Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, hQ, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  exact Env.SpineRewrite_m119D.of_field hk hget hQ hrK hwK hP hrN hwP

theorem Env.FoldFieldRewriteAt_m109C.spine_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω') :
    Env.SpineRewrite_m119D N u Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, hQ, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  exact Env.SpineRewrite_m119D.of_field hk hget hQ hrK hwK hP hrN hwP

/-- WRAP-V-F (EC form) has the shape of a REAL step, with the rider. -/
theorem Env.FoldWrapVStepEC_m72D.spine_m119D {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.FoldWrapVStepEC_m72D Mb D Δ Γ Ω Ω') :
    ∃ N u, Env.SpineRewrite_m119D N u Ω Ω' ∧ Value.MbFoldBack_m119D N u := by
  obtain ⟨i, π, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, -,
    hget, hQ, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact ⟨N, _, Env.SpineRewrite_m119D.of_field hk hget hQ hrK hwK hP hrN hwP,
    Value.MbFoldBack_m119D.vmlWrap_m119D⟩

/-- **The variable nodes across a REAL-shaped step** (no residue): a variable node of the new
    binding off the rewritten subtree is the old binding's (a write strictly below a variable
    node would enter it at `.var`, which no folded spine crosses); one of the new node is one of
    the old node (the rider). -/
theorem Env.VarBack_m119D.of_spine {N u : Value} {Ω Ω' : Env}
    (h : Env.SpineRewrite_m119D N u Ω Ω')
    (hmb : ∀ (R : PathElems) (name : String) (w : Value), Read u R (.var name w) →
      ∃ R', Read N R' (.var name w)) :
    Env.VarBack_m119D Ω Ω' := by
  obtain ⟨i, b, root, out, π, hget, hsp, hr, hW, rfl⟩ := h
  have hbind := Env.bindings_update Ω i out hget
  have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  intro q hq P name w hrd
  rw [hbind] at hq
  rcases List.mem_or_eq_of_mem_set hq with hq | rfl
  · exact ⟨q, hq, P, hrd⟩
  · have hrd' : Read out P (.var name w) := hrd
    by_cases hS : ∀ T, P ≠ π ++ T
    · obtain ⟨r, hrd0, hrel⟩ := hW.read_back_nonext hr hS hrd'
      rcases hrel with hrr | ⟨T, hπ, hwr, -⟩
      · subst hrr
        exact ⟨(b, root), hmem, P, hrd0⟩
      · exfalso
        cases T with
        | nil => exact hS [] (by simpa using hπ.symm)
        | cons e T' =>
            have he := Write.var_head_m119D hwr
            subst he
            exact hsp.var_bot_not_mem.1 (by rw [hπ]; simp)
    · push Not at hS
      obtain ⟨T, rfl⟩ := hS
      obtain ⟨m, hm, hmT⟩ := Read.split hrd'
      rw [Read.det hm hW.readback] at hmT
      obtain ⟨R', hR'⟩ := hmb T name w hmT
      exact ⟨(b, root), hmem, π ++ R', hr.append hR'⟩

end BorrowCheck.LLBCA

end
