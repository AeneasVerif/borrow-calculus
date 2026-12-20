module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRider119
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksDeadSources
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed
public import BorrowCheck.LLBCA.Proofs.ProtWP2

@[expose] public section

/-! # F‴ₕ across a node rewrite on a folded spine (low layer)

Proof-only. Round m203A moved these four declarations here, unchanged and under their names,
from `Environment/HidingShapesKeepHid119.lean` (round m119D; see that file's header for the
argument), so that `Reorg/RetargetOne.lean` and the fold-pass files below
`HidingShapesKeepHid119.lean` can transport F‴ₕ (`Env.FksViewHidUnprot_m112D`) across their
one-node rewrites instead of reading the row `Env.SimKitOpen.fksVA` (plan round K3,
`reports/bc3-wC-m193.md`):

* `Value.FoldedSpineAlong.pinBlocks_fold_m112D`, `Value.FoldedSpineAlong.blocker_ownHidden_m112D`;
* `Value.InsideFoldedHidingIn.back_ext_m119D`;
* `Env.FksViewHidUnprot_m112D.rewrite_m119D` (since round m375B a corollary of
  `Env.FksViewHidUnprot_m112D.rewriteNV_m375B`, whose non-visibility premise is on the old node's
  mutable borrows only).
-/

namespace BorrowCheck.LLBCA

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
  | variants => exact hb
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

/-- **F‴ₕ across a rewrite of a node of a named binding at a folded-spine position whose old
    node's mutable borrows are not visible** (round m375B: round m119D's
    `Env.FksViewHidUnprot_m112D.rewrite_m119D` with its premise `¬ root.VisibleAlong π` weakened
    to what the proof reads, so that a rewrite of a VISIBLE activated node — whose content is never
    visible — is covered, V1-R1), keeping the hidden lifetimes and the anchor pairs (round m119D; no residue): the
    borrows off the rewritten subtree are the source's; a strict ancestor of the rewritten node
    is at a pinnable position (the only blockers on a folded spine are folds hiding the chain,
    and `hcons`: constructed ADTs hide nothing), so `hidden_pinned` (2) protects its initial
    lifetime and it is no subject (round m112D's `Env.FksVAChangedUnprot_m112D.of_pinnable`,
    used directly); a borrow of the new node is the old node's, with the same content
    (`Value.MbFoldBack_m119D`). -/
theorem Env.FksViewHidUnprot_m112D.rewriteNV_guard_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out N u : Value} {π : PathElems}
    (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hp2 : Env.HiddenPinned2 Γ Ω)
    (hcons : ∀ P T n αs τs vs ηs ζ φ, Read root P (.adt T n true αs τs vs ηs ζ φ) → ηs = [])
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hsp : root.FoldedSpineAlong π)
    (hnvN : ∀ (R' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read N R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ¬ root.VisibleAlong (π ++ R'))
    (hr : Read root π N) (hW : Write root π u out)
    (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u)
    (hcross2 : ∀ (S : PathElems) (e : PathElem) (T' : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      π = S ++ e :: T' → Read root S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      Read out S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      ¬ (Ω.update i out).VisiblePath ⟨i, S⟩ → a ≠ α₀ →
      a ∈ Ω.hidden → a ∉ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain ⟨i, S⟩ a →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w' τ_p) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) := by
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hH hA
  have hC : Env.chain (Ω.update i out) = Env.chain Ω :=
    funext fun a => Env.chain_congr_perm hH hA a
  have hPr : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hgeti : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [hbind, List.getElem?_set_self hlt]
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hrd hvis hne hdisj
  rw [hK]
  have hfi : ∀ {γ : Lifetime} {S' : PathElems}, out.InsideFoldedHidingIn γ (Env.chain Ω γ) S' →
      (Ω.update i out).InsideFoldedHidingChain ⟨i, S'⟩ γ := fun hin =>
    Env.insideFoldedHidingChain_iff_value.mpr ⟨_, out, hgeti, by rw [hC]; exact hin⟩
  have hfo : ∀ {γ : Lifetime} {S' : PathElems}, Ω.InsideFoldedHidingChain ⟨i, S'⟩ γ →
      root.InsideFoldedHidingIn γ (Env.chain Ω γ) S' := fun hi => by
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
      have hdisj₀ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧
            ¬ Ω.InsideFoldedHidingChain ⟨k, S⟩ α₀) ∨
          (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧
            ¬ Ω.InsideFoldedHidingChain ⟨k, S⟩ a) :=
        hdisj.imp
          (fun ⟨hh, hnp, hf⟩ =>
            ⟨List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)),
              hPr ▸ hnp, fun hi => hf (hfi ((hfo hi).nonext_m77B hW hr hS))⟩)
          (fun ⟨hh, hnp, hf⟩ =>
            ⟨List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp hh)),
              hPr ▸ hnp, fun hi => hf (hfi ((hfo hi).nonext_m77B hW hr hS))⟩)
      rcases hrel with hrr | ⟨T, hπ, hwr, -⟩
      · subst hrr
        refine h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨_, root, hget, hrd0⟩)
          ?_ hne hdisj₀
        rintro ⟨y, v, hv, hvv⟩
        have hv' : Ω.bindings[k]? = some (.named y, v) := hv
        rw [hget] at hv'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
        exact hvis ⟨x, out, hgeti, (hW.visibleAlong_nonext hS).mpr hvv⟩
      · cases T with
        | nil => exact (hS [] (by simpa using hπ.symm)).elim
        | cons e T' =>
            obtain ⟨w, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwr
            rcases hdisj₀ with ⟨hh₀, hnp, hnf₀⟩ | ⟨hh₀, hnp, hnf₀⟩
            · exfalso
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
                (EnvRead.iff_bindings.mpr ⟨_, root, hget, hrd0⟩) hpin (List.mem_toFinset.mp hh₀))
            · exact hcross2 S e T' ℓ α₀ a τ_p_0 τ_p w w' hπ hrd0 hrd'' hvis hne
                (List.mem_toFinset.mp hh₀) hnp hnf₀
    · push Not at hS
      obtain ⟨T, rfl⟩ := hS
      obtain ⟨m, hm, hmT⟩ := Read.split hrd''
      rw [Read.det hm hW.readback] at hmT
      obtain ⟨R', w, hR', htr, hback⟩ := hmb.1 T ℓ α₀ a τ_p_0 τ_p w' hmT
      refine htr _ (h ⟨k, π ++ R'⟩ ℓ α₀ a τ_p_0 τ_p w
        (EnvRead.iff_bindings.mpr ⟨_, root, hget, hr.append hR'⟩) ?_ hne ?_)
      · rintro ⟨y, v, hv, hvv⟩
        have hv' : Ω.bindings[k]? = some (.named y, v) := hv
        rw [hget] at hv'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
        exact hnvN R' ℓ α₀ (some a) τ_p_0 τ_p w hR' hvv
      · exact hdisj.imp
          (fun ⟨hh, hnp, hf⟩ =>
            ⟨List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)),
              hPr ▸ hnp, fun hi => hf (hfi ((hfo hi).back_ext_m119D hW hr (hback α₀ _)))⟩)
          (fun ⟨hh, hnp, hf⟩ =>
            ⟨List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp hh)),
              hPr ▸ hnp, fun hi => hf (hfi ((hfo hi).back_ext_m119D hW hr (hback a _)))⟩)
  · have hne' : (Ω.update i out).bindings[k]? = Ω.bindings[k]? := by
      rw [hbind, List.getElem?_set_ne (Ne.symm hki)]
    have hb'' : Ω.bindings[k]? = some (b', u') := by
      rw [← hne']
      exact hb'
    refine h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨b', u', hb'', hrd'⟩)
      (fun ⟨y, v, hv, hvv⟩ => hvis ⟨y, v, hne'.trans hv, hvv⟩) hne ?_
    refine hdisj.imp
      (fun ⟨hh, hnp, hf⟩ =>
        ⟨List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)), hPr ▸ hnp, fun hi => ?_⟩)
      (fun ⟨hh, hnp, hf⟩ =>
        ⟨List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp hh)), hPr ▸ hnp, fun hi => ?_⟩)
    · obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
      refine hf (Env.insideFoldedHidingChain_iff_value.mpr ⟨b₀, v₀, ?_, ?_⟩)
      · exact (show (Ω.update i out).bindings[(⟨k, S⟩ : Path).pos]? = _ from hne').trans hb₀
      · rw [hC]; exact hin
    · obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
      refine hf (Env.insideFoldedHidingChain_iff_value.mpr ⟨b₀, v₀, ?_, ?_⟩)
      · exact (show (Ω.update i out).bindings[(⟨k, S⟩ : Path).pos]? = _ from hne').trans hb₀
      · rw [hC]; exact hin

theorem Env.FksViewHidUnprot_m112D.rewriteNV_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out N u : Value} {π : PathElems}
    (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hp2 : Env.HiddenPinned2 Γ Ω)
    (hp2V : Env.CurHiddenPinned2V Γ Ω)
    (hcons : ∀ P T n αs τs vs ηs ζ φ, Read root P (.adt T n true αs τs vs ηs ζ φ) → ηs = [])
    (hi : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hsp : root.FoldedSpineAlong π)
    (hnvN : ∀ (R' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read N R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ¬ root.VisibleAlong (π ++ R'))
    (hr : Read root π N) (hW : Write root π u out)
    (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) := by
  refine h.rewriteNV_guard_m375B hp2 hcons hget hH hA hsp hnvN hr hW hmb ?_
  intro S e T' ℓ α₀ a τ_p_0 τ_p w _ hπ hrd0 _ _ _ ha hnp hnf₀
  exfalso
  have hsS : root.FoldedSpineAlong S :=
    Value.FoldedSpineAlong.prefix_m73D (B := e :: T') (by rw [← hπ]; exact hsp)
  have hpin : Ω.PinnablePath a ⟨i, S⟩ := by
    refine ⟨x, root, hget, fun P₁ e₁ P₂ w₁ hS₁ hR₁ hb₁ => ?_⟩
    have hsS₁ : root.FoldedSpineAlong (P₁ ++ e₁ :: P₂) := by
      rw [← hS₁]
      exact hsS
    obtain ⟨η, hη, hHη⟩ := Value.FoldedSpineAlong.blocker_ownHidden_m112D hsS₁ hR₁ hb₁
    obtain ⟨T₁, n₁, cons₁, αs₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, rfl, hη₁⟩ := Value.ownHidden_mem hη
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
  exact hnp (hp2V ⟨i, S⟩ ℓ α₀ a τ_p_0 τ_p w (EnvRead.iff_bindings.mpr ⟨_, root, hget, hrd0⟩)
    (fun hout => Nat.not_le_of_lt hi hout) hpin ha)

/-- **F‴ₕ across a rewrite of a node of a named binding at a folded-spine position that is not
    visible** (round m119D; since round m375B the instance of
    `Env.FksViewHidUnprot_m112D.rewriteNV_m375B` at an invisible position: below an invisible
    position nothing is visible). -/
theorem Env.FksViewHidUnprot_m112D.rewrite_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out N u : Value} {π : PathElems}
    (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hp2 : Env.HiddenPinned2 Γ Ω)
    (hp2V : Env.CurHiddenPinned2V Γ Ω)
    (hcons : ∀ P T n αs τs vs ηs ζ φ, Read root P (.adt T n true αs τs vs ηs ζ φ) → ηs = [])
    (hi : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hsp : root.FoldedSpineAlong π) (hnv : ¬ root.VisibleAlong π)
    (hr : Read root π N) (hW : Write root π u out)
    (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) :=
  h.rewriteNV_m375B hp2 hp2V hcons hi hget hH hA hsp
    (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hr hnv R') hr hW hmb

end BorrowCheck.LLBCA

end
