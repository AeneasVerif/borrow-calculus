module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndLand285
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersWalk252
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkChain
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchDef

/-!
# The stored landing clause along the post-phase walk (round m289A, EL-2)

Plan row EL-2 of `reports/bc3-wI-m285.md`, with the step clause of `reports/bc3-wC-m286.md`
(`Env.WalkLeafEncl_m286C`, a conjunct of `Env.PostWalkStepW` since round m289A): `loans_landed`
(`Env.LoansLandedOuter`) is carried by every step of the post-phase walk, and so from the End's
entry to the walk's exit with no row (`Env.LoansLandedOuter.walkExit_m289A`), the start being
`Env.LoansLandedOuter.walkStart_m285I`.

The carry is the P3-N twin (`Env.PostWalkStepW.tuN_m252B`) through "landed = not exposed, or
inside a fold hiding the chain" (`Value.landedAt_iff_m285I`):
* a W step is its leaf write followed by a chain of header writes certified by clause 4
  (`Value.RaiseWrap.hdrChainKB_m252B`); the subjects pull back across the header chain
  (`Value.HdrChain.landSubject_back_m289A`) and their landing moves forward along it
  (`Value.HdrChainKB_m252B.landedAt_m289A`: spines back, deep `⊥` by the certificate, activated
  contents and hiding folds kept);
* across the leaf write (`Value.landedGate_write_m289A`): a subject off the leaf is the old one,
  landed as before (`Value.LandedAt.write_noRes_m285I`: the leaf holds no live reservation); below
  the leaf it is off every folded spine (⊥, VML, `RL(false)`) or in the ARL's activated content;
  at the leaf: a `⊥` or an ARL is no subject, `RL(false)` is the soft subject at the same initial
  lifetime as the de-reserved `RL(true)` (landed before, `Value.LandedAt.write_at_m1w3`), and a VML
  is a new hard subject of lifetime `ρ`: hidden `ρ` by the step's conjunct
  `Env.WalkLeafEncl_m286C` (inside a fold hiding its chain), unhidden `ρ` frozen by
  `Env.WalkLeafOk` (so outside the clause's gate);
* a gated DEAD-RIGHT-F step writes a dead borrow (no subject at it, no spine below it); an
  ARL-LIFT step writes `SL(…SL(ARL(N)))` (no subject at it or at its shared loans, the rest in
  the ARL's activated content).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The environment wrapper -/

/-- **`loans_landed` (stored clause) across a one-binding update from a value-level carry**
    (round m289A; the shape of `Env.LoansLandedOuter.updateCut_m98I`): at an outer binding the
    gated landing of the old root gives the gated landing of the new root (`hv`); the other
    bindings are unchanged; the anchor chains are kept (`hH`, `hA`). -/
theorem Env.LoansLandedOuter.updateOf_m289A {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root new : Value} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root))
    (hv : Ω.curFrame.bindings.length ≤ i →
      (∀ X a, root.LandSubjectAt X a → (a ∈ Ω.hidden ∨ a ∉ Γ.frozen) → root.LandedAt D Ω X a) →
      ∀ X a, new.LandSubjectAt X a → (a ∈ Ω.hidden ∨ a ∉ Γ.frozen) → new.LandedAt D Ω X a)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r P α₀ hb hlP hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := hc.imp (hH α₀).mp id
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact (hv hle₀ (fun X a hl hg => h j x' root X a hget hl hle₀ hg) P α₀ hlP hc₀).of_chain_kst
      (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hlP hle₀ hc₀).of_chain_kst (hC α₀)

/-! ### Across one write -/

/-- **Gated landing across the write of a node** (round m289A): a subject off the written path
    is the old one, landed as before (`Value.LandedAt.write_noRes_m285I`, the written node holding
    a live reservation only if the old one does, `hxu`); below the written node it is off every
    folded spine or in activated content (`hbelow`); at the written node it is landed by `hat`. -/
theorem Value.landedGate_write_m289A {E : Env} {G : Lifetime → Prop} {root new x old : Value}
    {W : PathElems}
    (h : ∀ X a, root.LandSubjectAt X a → G a → root.LandedAt D E X a)
    (hrd : Read root W old) (hwr : Write root W x new) (hxu : x.HoldsLiveRes → old.HoldsLiveRes)
    (hbelow : ∀ e Y a, x.LandSubjectAt (e :: Y) a →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hat : ∀ a, x.LandSubjectAt [] a → G a → new.LandedAt D E W a) :
    ∀ X a, new.LandSubjectAt X a → G a → new.LandedAt D E X a := by
  intro X a hl hg
  by_cases hWX : W <+: X
  · obtain ⟨T, rfl⟩ := hWX
    obtain ⟨n, hrn, hn⟩ := hl.split_tuD
    obtain ⟨m, hm, hmT⟩ := Read.split hrn
    obtain rfl := Read.det hm hwr.readback
    cases T with
    | nil =>
        obtain rfl := Read.det hmT (.base rfl rfl)
        rw [List.append_nil]
        exact hat a hn hg
    | cons e Y =>
        rcases hbelow e Y a (Value.LandSubjectAt.of_read_tuD hmT hn) with hns | harl
        · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2
        · obtain ⟨Q₀, R, u, hEq, hru, hu⟩ := harl
          exact .inr (.inr (.inl ⟨W ++ Q₀, R, u, by rw [hEq, List.append_assoc],
            hwr.readback.append hru, hu⟩))
  · have hl₀ : root.LandSubjectAt X a :=
      Value.LandSubjectAt.write_tuD hl (Write.reverse_tuD hwr hrd) hWX
    exact (h X a hl₀ hg).write_noRes_m285I hwr hrd hWX hxu

/-! ### Header chains -/

/-- **A landing subject after a chain of header writes was one before**
    (`Value.LandSubjectAt.hdr_back_m132D` step by step). -/
theorem Value.HdrChain.landSubject_back_m289A {r out : Value} (hch : Value.HdrChain r out) :
    ∀ {X : PathElems} {a : Lifetime}, out.LandSubjectAt X a → r.LandSubjectAt X a := by
  induction hch with
  | refl => exact fun h => h
  | step hr hx hw _ ih => exact fun h => Value.LandSubjectAt.hdr_back_m132D hw hr hx (ih h)

/-- **Landing is kept along a certified chain of header writes** (round m289A): spines pull back
    (`Value.FoldedSpineAlong.hdr` reversed), deep `⊥` moves forward by clause 4
    (`Value.BelowBotD.write_raise_m252B`), activated contents and hiding folds are kept
    (`Value.InArlArbContent.hdr`, `Value.InsideFoldedHidingChainAlong.hdr`). -/
theorem Value.HdrChainKB_m252B.landedAt_m289A {r out : Value} (hch : Value.HdrChainKB_m252B D r out)
    {E : Env} : ∀ {X : PathElems} {a : Lifetime}, r.LandedAt D E X a → out.LandedAt D E X a := by
  induction hch with
  | refl => exact fun h => h
  | @step v v₁ v' Z T n αs θ τs τs' vs ηs ζ φ hr hl hw _ ih =>
      intro X a h
      have hx : Value.HdrStep (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
          (.adt T n false (some (αs, θ)) τs' vs ηs ζ φ) :=
        ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
      apply ih
      rcases h with hns | hbb | harl | hfc
      · exact .inl fun hs' => hns (Value.FoldedSpineAlong.hdr (Write.reverse_tuD hw hr)
          hw.readback hx.symm hs')
      · exact .inr (.inl (hbb.write_raise_m252B hw hr hl))
      · exact .inr (.inr (.inl (harl.hdr hw hr hx)))
      · exact .inr (.inr (.inr (hfc.hdr hw hr hx)))

/-! ### The W step -/

/-- **A raise reads its wrapped node, and a de-reservation's node is the live reservation of the
    leaf's lifetimes** (round m289A). -/
theorem Value.RaiseWrap.leaf_m289A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    Read K P c ∧ ∀ (ℓ : LoanId) (α₀ : Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool)
      (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty),
      lf = .res ℓ α₀ τ_p v_c vis β₀ β τ_f τs_l →
      ∃ α, c = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc =>
      exact ⟨Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrc⟩,
        fun _ _ _ _ _ _ _ _ _ he => by cases he⟩
  | leafVml hk _ _ _ _ _ hrN =>
      exact ⟨Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrN⟩,
        fun _ _ _ _ _ _ _ _ _ he => by cases he⟩
  | leafRes hk _ _ _ _ _ hrc =>
      refine ⟨Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrc⟩,
        fun _ _ _ _ _ _ _ _ _ he => ?_⟩
      cases he
      exact ⟨_, rfl⟩
  | leafArl hk _ _ _ _ _ hrN =>
      exact ⟨Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrN⟩,
        fun _ _ _ _ _ _ _ _ _ he => by cases he⟩
  | step hk _ _ _ _ _ hrK₁ _ _ _ _ _ ih =>
      exact ⟨Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrK₁.append ih.1⟩, ih.2⟩

/-- **Below a walk leaf**, a landing subject is off every folded spine (`⊥`, VML, `RL(false)`) or
    in the ARL's activated content. -/
theorem Value.WrapLeaf.belowBuried_m289A (lf : Value.WrapLeaf) (c : Value) {e : PathElem}
    {Y : PathElems} {a : Lifetime} (h : (lf.node c).LandSubjectAt (e :: Y) a) :
    ¬ (lf.node c).FoldedSpineAlong (e :: Y) ∨ (lf.node c).InArlArbContent (e :: Y) := by
  cases lf with
  | bot τ_b => exact .inl fun hs => by simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hs
  | vml ρ τ_N => exact .inl fun hs => by simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hs
  | res ℓ α₀ τ_p v_c vis β₀ β τ_f τs_l =>
      exact .inl fun hs => by simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hs
  | arl α' τ_p' τ_c' β' X₀ =>
      refine .inr ?_
      obtain ⟨n, hrn, -⟩ := h.split_tuD
      obtain ⟨y, hy, -⟩ := Read.cons_iff.mp hrn
      cases e with
      | loan => exact ⟨[], Y, _, rfl, .base rfl rfl, .inr ⟨α', τ_p', τ_c', β', X₀, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse =>
          simp [Value.WrapLeaf.node, Value.childAt] at hy

/-- **`loans_landed` (stored clause) across a W step of the post-phase walk** (round m289A, EL-2):
    the step's raise is its leaf write followed by a certified chain of header writes
    (`Value.RaiseWrap.hdrChainKB_m252B`); across the leaf write by `Value.landedGate_write_m289A`
    (at the leaf: `⊥` / ARL no subject; `RL(false)` the de-reserved `RL(true)`'s soft twin at the
    same lifetime, landed before; a VML of hidden `ρ` inside a fold hiding its chain — the step's
    conjunct `Env.WalkLeafEncl_m286C` — and of unhidden `ρ` frozen by `Env.WalkLeafOk`, outside the
    gate); along the chain by `Value.HdrChainKB_m252B.landedAt_m289A`. The hidden lifetimes and
    anchor pairs are kept (`hH`, `hA`: `Env.PostWalkCarry`). No row. -/
theorem Env.LoansLandedOuter.postWalkStepW_m289A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hs : Env.PostWalkStepW D Δ Γ Tr Ω Ω')
    (hH : Ω'.hidden = Ω.hidden) (hA : Ω'.anchors = Ω.anchors)
    (h : Env.LoansLandedOuter D Γ Ω) : Env.LoansLandedOuter D Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK, hrw,
    -, hleaf, hencl, -, -, -, -, hwK, rfl, -⟩ := hs
  obtain ⟨K'', hwKK, hchK⟩ := hrw.hdrChainKB_m252B T n αs θ₀ τs τs vs vs' ηs ζ φ rfl rfl
  obtain ⟨r, hwr⟩ := read_write_exists hrK K''
  have hwl : Write root (Q ++ P) (lf.node c) r := Write.append hrK hwKK hwr
  have hch : Value.HdrChainKB_m252B D r out := hchK.lift hwr.readback (Write.overwrite hwr hwK)
  obtain ⟨hrc, hres⟩ := hrw.leaf_m289A
  have hru : Read root (Q ++ P) c := hrK.append hrc
  have hxH : ¬ (lf.node c).HoldsLiveRes := lf.not_holdsLiveRes_m252B c
  refine Env.LoansLandedOuter.updateOf_m289A h hget (fun hi hroot => ?_) (fun a => by rw [hH])
    (fun p => by rw [hA])
  have hr' : ∀ X a, r.LandSubjectAt X a → (a ∈ Ω.hidden ∨ a ∉ Γ.frozen) → r.LandedAt D Ω X a := by
    refine Value.landedGate_write_m289A hroot hru hwl (fun hx => absurd hx hxH)
      (fun e Y a hl => Value.WrapLeaf.belowBuried_m289A lf c hl) fun a hn hg => ?_
    have hK : Value.HeadKeptTuD true c (lf.node c) := fun _ _ => hxH
    cases lf with
    | bot τ_b =>
        exfalso
        rcases Value.LandSubjectAt.nil_cases hn with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
        · cases he
        · cases he
        · cases he
        · simp [Value.WrapLeaf.node, Value.SoftNode] at hsn
    | vml ρ τ_N =>
        obtain rfl : a = ρ := by
          rcases Value.LandSubjectAt.nil_cases hn with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
          · cases he
          · simp only [Value.WrapLeaf.node, Value.virtualMutLoan.injEq] at he
            exact he.1.symm
          · cases he
          · simp [Value.WrapLeaf.node, Value.SoftNode] at hsn
        by_cases hh : a ∈ Ω.hidden
        · exact .inr (.inr (.inr ((hencl hi a τ_N rfl hh).write_at_m1w3 hwl)))
        · exact absurd ((hleaf hi).resolve_right hh) (hg.resolve_left hh)
    | res ℓ α₀ τ_p v_c vis β₀ β τ_f τs_l =>
        obtain rfl : a = α₀ := by
          rcases Value.LandSubjectAt.nil_cases hn with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
          · cases he
          · cases he
          · cases he
          · simp only [Value.WrapLeaf.node, Value.SoftNode] at hsn
            exact hsn.symm
        obtain ⟨α, rfl⟩ := hres ℓ a τ_p v_c vis β₀ β τ_f τs_l rfl
        have hl₀ : root.LandSubjectAt (Q ++ P) a :=
          .inl (.inr ⟨ℓ, a, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, hru, .inl rfl⟩)
        exact (hroot _ a hl₀ hg).write_at_m1w3 hwl hru hK hxH
    | arl α' τ_p' τ_c' β' X₀ =>
        exfalso
        rcases Value.LandSubjectAt.nil_cases hn with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
        · cases he
        · cases he
        · cases he
        · simp [Value.WrapLeaf.node, Value.SoftNode] at hsn
  intro X a hl hg
  exact hch.landedAt_m289A (hr' X a (hch.toHdrChain.landSubject_back_m289A hl) hg)

/-! ### The DEAD-RIGHT-F and ARL-LIFT steps -/

/-- **`loans_landed` (stored clause) across a DEAD-RIGHT-F step** (round m289A): the written dead
    borrow is no landing subject and no folded spine passes it
    (`Env.LoansLandedOuter.updateCut_m98I`). -/
theorem Env.LoansLandedOuter.foldDeadRight_m289A {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hfd : Env.FoldDeadRightAt D Δ Γ i Ω Ω')
    (hH : Ω'.hidden = Ω.hidden) (hA : Ω'.anchors = Ω.anchors)
    (h : Env.LoansLandedOuter D Γ Ω) : Env.LoansLandedOuter D Γ Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrM, hwP, -, -, -, -, -, rfl⟩ := hfd
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl hget' rfl rfl hwP
  have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget' rfl hrM
  refine h.updateCut_m98I hget (hrK.append hrK₁) (Write.append hrK hwK₁ hwK)
    (fun e Y hs => ?_) (fun a hx => ?_) (by simp [Value.HoldsLiveRes]) (fun a => by rw [hH])
    (fun p => by rw [hA])
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse =>
        simp [Value.FoldedSpineAlong] at hs
  · rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
    · cases he
    · cases he
    · cases he
    · simp [Value.SoftNode] at hsn

/-- **The node an ARL-LIFT writes, `SL(…SL(ARL(N)))`**: no landing subject at it, every one below
    it in the ARL's activated content, and it holds no live reservation. -/
theorem Value.shrWrapArl_buried_m289A (α' β' : Option Lifetime) (τ_p' τ_c' X : BC.Ty)
    (N : Value) : ∀ L : List (LoanId × Option Lifetime),
    (∀ a, ¬ (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)).LandSubjectAt [] a) ∧
    (∀ e Y a, (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)).LandSubjectAt
        (e :: Y) a →
      (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)).InArlArbContent (e :: Y)) ∧
    ¬ (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)).HoldsLiveRes
  | [] => by
      refine ⟨fun a hx => ?_, fun e Y a hl => ?_, by simp [Value.shrWrap_m117C, Value.HoldsLiveRes]⟩
      · rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
        · cases he
        · cases he
        · cases he
        · simp [Value.shrWrap_m117C, Value.SoftNode] at hsn
      · obtain ⟨n, hrn, -⟩ := hl.split_tuD
        obtain ⟨y, hy, -⟩ := Read.cons_iff.mp hrn
        cases e with
        | loan => exact ⟨[], Y, _, rfl, .base rfl rfl, .inr ⟨α', τ_p', τ_c', β', X, N, rfl⟩⟩
        | var | deref | cycle | bot | field | ifThenElse =>
            simp [Value.shrWrap_m117C, Value.childAt] at hy
  | (ℓ₀, γ) :: L => by
      obtain ⟨ih₁, ih₂, ih₃⟩ := Value.shrWrapArl_buried_m289A α' β' τ_p' τ_c' X N L
      refine ⟨fun a hx => ?_, fun e Y a hl => ?_, by simpa [Value.shrWrap_m117C, Value.HoldsLiveRes]
        using ih₃⟩
      · rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
        · cases he
        · cases he
        · cases he
        · simp [Value.shrWrap_m117C, Value.SoftNode] at hsn
      · obtain ⟨n, hrn, hn⟩ := hl.split_tuD
        obtain ⟨y, hy, hyY⟩ := Read.cons_iff.mp hrn
        cases e with
        | loan =>
            simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hy
            subst hy
            cases Y with
            | nil =>
                obtain rfl := Read.det hyY (.base rfl rfl)
                exact absurd hn (ih₁ a)
            | cons e' Y' =>
                exact Value.InArlArbContent.prepend (by simp [Value.shrWrap_m117C, Value.childAt])
                  (ih₂ e' Y' a (Value.LandSubjectAt.of_read_tuD hyY hn))
        | var | deref | cycle | bot | field | ifThenElse =>
            simp [Value.shrWrap_m117C, Value.childAt] at hy

/-- **`loans_landed` (stored clause) across an ARL-LIFT step** (round m289A): the written
    `SL(…SL(ARL(N)))` (`Value.shrWrapArl_buried_m289A`) by `Value.landedGate_write_m289A`. -/
theorem Env.LoansLandedOuter.arlLift_m289A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hs : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω')
    (hH : Ω'.hidden = Ω.hidden) (hA : Ω'.anchors = Ω.anchors)
    (h : Env.LoansLandedOuter D Γ Ω) : Env.LoansLandedOuter D Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, L, α', β', τ_p', τ_c',
    X, f', -, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, -, -, -, rfl, -⟩ := hs
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N))
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl hget' rfl rfl hwP
  have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) N :=
    .fieldAdt rfl hget' rfl hrN
  obtain ⟨hxl, hxb, hxH⟩ := Value.shrWrapArl_buried_m289A α' β' τ_p' τ_c' X N L
  exact h.updateOf_m289A hget (fun _ hroot => Value.landedGate_write_m289A hroot
      (hrK.append hrK₁) (Write.append hrK hwK₁ hwK) (fun hx => absurd hx hxH)
      (fun e Y a hl => .inr (hxb e Y a hl)) fun a hx => absurd hx (hxl a))
    (fun a => by rw [hH]) (fun p => by rw [hA])

/-! ### The walk -/

/-- **`loans_landed` (stored clause) across a step of the post-phase walk** (round m289A, EL-2):
    W (`Env.LoansLandedOuter.postWalkStepW_m289A`), gated DEAD-RIGHT-F
    (`Env.LoansLandedOuter.foldDeadRight_m289A`), ARL-LIFT
    (`Env.LoansLandedOuter.arlLift_m289A`). No row. -/
theorem Env.LoansLandedOuter.postWalkStep_m289A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (hH : Ω'.hidden = Ω.hidden) (hA : Ω'.anchors = Ω.anchors)
    (h : Env.LoansLandedOuter D Γ Ω) : Env.LoansLandedOuter D Γ Ω' := by
  rcases hs with hW | ⟨i, hfd, -⟩ | hAL | hAW | hRD | hFF | hRC
  · exact h.postWalkStepW_m289A hW hH hA
  · exact h.foldDeadRight_m289A hfd hH hA
  · exact h.arlLift_m289A hAL hH hA
  · /- round m332A: an AW step updates a current-frame binding -/
    obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := hAW.rootData
    exact h.updateOf_m289A hget (fun hle => absurd hle (Nat.not_le.mpr hi))
      (fun a => by rw [hH]) (fun p => by rw [hA])
  · /- round m391A: a RAISE-DR step updates a current-frame binding -/
    obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := hRD.rootData
    exact h.updateOf_m289A hget (fun hle => absurd hle (Nat.not_le.mpr hi))
      (fun a => by rw [hH]) (fun p => by rw [hA])
  · /- round m605B: an FF-NORM step updates a current-frame binding -/
    obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := hFF.rootData
    exact h.updateOf_m289A hget (fun hle => absurd hle (Nat.not_le.mpr hi))
      (fun a => by rw [hH]) (fun p => by rw [hA])
  · /- round m620A: an RC-W step updates a current-frame binding -/
    obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := hRC.rootData
    exact h.updateOf_m289A hget (fun hle => absurd hle (Nat.not_le.mpr hi))
      (fun a => by rw [hH]) (fun p => by rw [hA])

/-- **`loans_landed` (stored clause) along the post-phase walk** (round m289A): step by step,
    the hidden lifetimes and anchor pairs kept by `Env.PostWalkStep.carry`. -/
theorem Env.LoansLandedOuter.postWalk_m289A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω_w : Env}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (h : Env.LoansLandedOuter D Γ Ω) : Env.LoansLandedOuter D Γ Ω_w := by
  induction hwalk with
  | refl => exact h
  | tail hpre hstep ih =>
      obtain ⟨-, hinv₁, hfks₁, -⟩ := Env.postWalk_carry hpre hinv hfks
      obtain ⟨-, -, -, -, hh, ha, -⟩ := hstep.carry hinv₁ hfks₁
      exact ih.postWalkStep_m289A hstep hh ha

/-- **`loans_landed` (stored clause) at the exit of the post-phase walk, from `sim_inv` at the
    End's entry, with no row** (round m289A, EL-2; plan row EL-5's landing half): the walk start
    (`Env.LoansLandedOuter.walkStart_m285I`, its `hidden ∩ frozen = ∅` from `hidden_wf` at the
    walk start) carried along the walk (`Env.LoansLandedOuter.postWalk_m289A`). B8
    (`reorganization_endLifetimes_caller_framed_of`) has every hypothesis (`hstart` is its
    `SimInvariantCore` / `FrozenKillStepsPreWrap` pair at `Ω'.dropDeadHidden`); its reader
    `Env.SimInvariantPending.endKit_bridge_m200B` is not changed in this round. -/
theorem Env.LoansLandedOuter.walkExit_m289A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Tr : Nat → Lifetime → Prop} {Ω Ω_f Ω' Ω_w : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω)
    (hstart : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden ∧
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha) Tr)
      Ω'.dropDeadHidden Ω_w) :
    Env.LoansLandedOuter D (Γ.endLifetimes Alpha) Ω_w :=
  Env.LoansLandedOuter.postWalk_m289A hwalk hstart.1 hstart.2
    (Env.LoansLandedOuter.walkStart_m285I hinv hgroup hchecked hmetadata
      hstart.1.hiddenWf.hidden_not_frozen_m147D hS)

end BorrowCheck.LLBCA

end
