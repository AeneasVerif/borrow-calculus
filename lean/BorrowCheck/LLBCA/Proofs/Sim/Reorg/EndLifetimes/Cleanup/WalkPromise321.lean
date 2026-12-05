module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPromise316
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkLand285
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkFree312

/-!
# TCP-S along the post-phase walk, and the promise half at the walk exit (round m321A, EL-4)

Plan row EL-4 of `reports/bc3-wI-m285.md`: TCP-S (`Env.TrackedCrossPromise`) is carried by every
step of the post-phase walk, at every family whose frozen sets contain the walk context's (in
particular at `(H₀, Γ.frozen)`, `H₀` the hidden lifetimes at the End's entry, the family of
`Env.TrackedCrossPromise.walkStart_m316A`). With the exit conversion
`Env.PromiseLandedOuter.of_tcpHid_m285I` and the member fact at the walk's exit it gives the stored
clause `promise_landed` (`Env.PromiseLandedOuter`) at the exit (`Env.PromiseLandedOuter.walkExit_m321A`).

TCP-S has no crossing premise: a write above a borrow can only make it unexposed (or keep it), a
write in its content only changes the subjects and the promise walk below the write. The carry is
the tracking-aware pull-back `Value.TCPBackT_m316A` at the walked binding:
* a W step is its leaf write followed by a certified chain of header writes
  (`Value.RaiseWrap.hdrChainKB_m252B`); across the leaf write by
  `Value.TCPBackT_m316A.leafWrite_m321A` (the dead-end transport `Value.TCPBack_m55A.deadEnd`
  generalized to the walk's leaves): a borrow at or below the leaf is unexposed (no folded spine
  below `⊥`, VML, `RL(false)`; activated content below an ARL); a subject below the leaf is off
  every folded spine or in activated content; at the leaf, `⊥` and ARL are no subject, `RL(false)`
  is the de-reserved `RL(true)`'s soft twin at the same initial lifetime
  (`Value.PromiseLanded.write_at_m321A`), and a VML is a new hard subject of lifetime `ρ`: hidden
  `ρ` by the step's conjunct `Env.WalkLeafEncl_m286C` (inside a fold hiding its chain, the fifth
  disjunct of `Value.PromiseLanded`), unhidden `ρ` frozen by `Env.WalkLeafOk` (outside the gate);
  along the chain by `Value.HdrChainKB_m252B.tcpBack_m321A` (each header write: spines back, deep
  `⊥` forward by clause 4, activated contents and hiding folds kept, the promise walk ignoring
  fold headers);
* a gated DEAD-RIGHT-F step writes a dead borrow (`Value.TCPBack_m55A.deadEnd`);
* an ARL-LIFT step writes `SL(…SL(ARL(N)))` (no subject at it, every borrow and subject below it in
  the ARL's activated content).

No hypothesis, no row: the walk carry reads only the step relations' conjuncts.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The tracking-aware pull-back: composition and the environment form -/

/-- **The tracking-aware pull-back composes.** -/
theorem Value.TCPBackT_m316A.trans_m321A {L Φ : Nat → Finset Lifetime} {k : Nat}
    {E₁ E₂ E₃ : Env} {a b c : Value} (h₁ : Value.TCPBackT_m316A D L Φ k E₁ E₂ a b)
    (h₂ : Value.TCPBackT_m316A D L Φ k E₂ E₃ b c) : Value.TCPBackT_m316A D L Φ k E₁ E₃ a c := by
  intro S ℓ α₀ α τ_p_0 τ_p w X x hm htr hx hl ha
  rcases h₂ S ℓ α₀ α τ_p_0 τ_p w X x hm htr hx hl ha with hp |
      ⟨S₁, ℓ₁, α₁, τ₁, τ₂, w₁, X₁, a₁, hm₁, htr₁, hx₁, hl₁, ha₁, hc₁⟩
  · exact .inl hp
  · rcases h₁ S₁ ℓ₁ α₀ α₁ τ₁ τ₂ w₁ X₁ a₁ hm₁ htr₁ hx₁ hl₁ ha₁ with hp |
        ⟨S₀, ℓ₀, α₂, τ₃, τ₄, w₀, X₀, a₀, hm₀, htr₀, hx₀, hl₀, ha₀, hc₀⟩
    · exact .inl (hc₁ hp)
    · exact .inr ⟨S₀, ℓ₀, α₂, τ₃, τ₄, w₀, X₀, a₀, hm₀, htr₀, hx₀, hl₀, ha₀, fun h => hc₁ (hc₀ h)⟩

/-- **TCP-S across the update of one binding**, given the tracking-aware pull-back at that binding
    where it is a named binding outside the current frame at depth `k` (through the
    fixed-environment form, `Env.TrackedCrossPromiseIn_m55A.updateT_m316A`). -/
theorem Env.TrackedCrossPromise.updateT_m321A {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.TrackedCrossPromise D L Φ Ω)
    (hget : Ω.bindings[i]? = some (b, root))
    (hback : ∀ k, Call.Env.outOffset (k + 1) Ω ≤ i → ∀ xn, b = .named xn →
      Value.TCPBackT_m316A D L Φ k Ω (Ω.update i out) root out)
    (hC : Env.ChainSubTuD Ω (Ω.update i out)) :
    Env.TrackedCrossPromise D L Φ (Ω.update i out) :=
  (h.toIn_m55A.updateT_m316A hget hback hC).toTCP fun _ => Finset.Subset.refl _

/-! ### Across the write of a walk leaf -/

/-- **Promise landing across a write at the subject's own position** of a node of the same head
    holding no live reservation (the twin of `Value.LandedAt.write_at_m1w3`): the promise walk
    ends at or above the subject, the spine above it is kept, deep `⊥`, activated contents and
    hiding folds are kept by a write at the path. -/
theorem Value.PromiseLanded.write_at_m321A {E E' : Env} {root out x n w₀ w : Value}
    {S Y : PathElems} {τ : BC.Ty} {a : Lifetime} (h : Value.PromiseLanded D E root S w₀ τ Y a)
    (hw : Write root (S ++ .deref :: Y) x out) (hwv : Write w₀ Y x w) (hrv : Read w₀ Y n)
    (hK : Value.HeadKeptTuD true n x) (hxH : ¬ x.HoldsLiveRes) (hC : Env.ChainSubTuD E E') :
    Value.PromiseLanded D E' out S w τ Y a := by
  rcases h with ⟨S₁, S₂, B, hY, hst⟩ | hns | hbb | harl | hc
  · refine .inl ⟨S₁, S₂, B, hY, hst.write_tuD hwv (fun e Z he => ?_) (fun _ m hm => ?_)
      (fun _ hx => absurd hx hxH)⟩
    · have h₁ := congrArg List.length hY
      have h₂ := congrArg List.length he
      simp only [List.length_append, List.length_cons] at h₁ h₂
      omega
    · obtain rfl := Read.det hm hrv
      exact hK
  · refine .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD hs
      (Write.reverse_tuD hwv hrv) fun e Z he => ?_))
    have h₁ := congrArg List.length he
    simp only [List.length_append, List.length_cons] at h₁
    omega
  · exact .inr (.inr (.inl (hbb.write_at_m1w3 hwv hrv hK hxH)))
  · exact .inr (.inr (.inr (.inl (harl.write_at_m1w3 hwv))))
  · have h' : Value.PromiseLanded D E out S w τ Y a :=
      .inr (.inr (.inr (.inr (hc.write_at_m1w3 hw))))
    exact h'.of_chain_m55A hC

/-- **The tracking-aware pull-back across the write of a walk leaf** (round m321A; the dead-end
    transport `Value.TCPBack_m55A.deadEnd` generalized): the written node `x` is no mutable
    borrow (`hxM`), every mutable borrow strictly below it on a folded spine is in its activated
    content (`hxB`), every landing subject strictly below it is off its folded spines or in its
    activated content (`hxS`), it holds no live reservation (`hxH`), and a subject at it, in the
    content of a borrow, untracked against `Φ k`, is promise-landed or is the image of one of the
    replaced node whose landing carries over (`hat`). -/
theorem Value.TCPBackT_m316A.leafWrite_m321A {L Φ : Nat → Finset Lifetime} {k : Nat}
    {E E' : Env} {root out x u : Value} {W : PathElems}
    (hw : Write root W x out) (hr : Read root W u)
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hxB : ∀ e Y ℓ α₀ α τ_p_0 τ_p w, Read x (e :: Y) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      x.FoldedSpineAlong (e :: Y) → x.InArlArbContent (e :: Y))
    (hxS : ∀ e Y a, x.LandSubjectAt (e :: Y) a →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hxH : ¬ x.HoldsLiveRes)
    (hat : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ w : Value) (Y : PathElems) (a : Lifetime),
      W = S ++ .deref :: Y → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → Write w₀ Y x w →
      Read w₀ Y u → x.LandSubjectAt [] a → a ∉ Φ k →
      Value.PromiseLanded D E' out S w τ_p Y a ∨
      ∃ a₀, w₀.LandSubjectAt Y a₀ ∧ a₀ ∉ Φ k ∧
        (Value.PromiseLanded D E root S w₀ τ_p Y a₀ → Value.PromiseLanded D E' out S w τ_p Y a))
    (hC : Env.ChainSubTuD E E') : Value.TCPBackT_m316A D L Φ k E E' root out := by
  intro S ℓ α₀ α τ_p_0 τ_p w X a hm htr hx hl ha
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨T, rfl⟩ := hWS
    cases T with
    | nil =>
        rw [List.append_nil] at hm
        exact hxM _ _ _ _ _ _ (Read.det hw.readback hm)
    | cons e Y =>
        obtain ⟨m, hrm, hmY⟩ := Read.split hm
        obtain rfl := Read.det hrm hw.readback
        have hsp := ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hx.1).2
        exact hx.2.2 ((hxB e Y ℓ α₀ α τ_p_0 τ_p w hmY hsp).under_m312A hw.readback)
  · obtain ⟨w₀, hm₀, hk⟩ := Write.mutBorrow_back_m55A hw hr hm hWS
    have hx₀ := hx.write_back_m55A hw hr hWS fun h => absurd h hxH
    rcases hk with ⟨hSW, rfl⟩ | ⟨Y, rfl, hwv, hrv⟩
    · exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hm₀, htr, hx₀, hl, ha,
        fun h => h.write_out_m55A hw (PathElems.not_prefix_content_m55A hWS hSW) hC⟩
    · by_cases hYX : Y <+: X
      · obtain ⟨T, rfl⟩ := hYX
        cases T with
        | nil =>
            rw [List.append_nil] at hl ⊢
            obtain ⟨n, hn, hnl⟩ := Value.LandSubjectAt.split_tuD hl
            obtain rfl := Read.det hn hwv.readback
            rcases hat S ℓ α₀ α τ_p_0 τ_p w₀ w Y a rfl hm₀ hwv hrv hnl ha with hP |
                ⟨a₀, hl₀, ha₀, hlift⟩
            · exact .inl hP
            · exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, Y, a₀, hm₀, htr, hx₀, hl₀, ha₀, hlift⟩
        | cons e T =>
            left
            obtain ⟨n, hn, hnl⟩ := Value.LandSubjectAt.split_tuD hl
            obtain ⟨m, hrm, hmT⟩ := Read.split hn
            obtain rfl := Read.det hrm hwv.readback
            rcases hxS e T a (Value.LandSubjectAt.of_read_tuD hmT hnl) with hns | harl
            · exact .inr (.inl fun hs =>
                hns ((Value.FoldedSpineAlong.append_iff_tuD hwv.readback).mp hs).2)
            · exact .inr (.inr (.inr (.inl (harl.under_m312A hwv.readback))))
      · have hl₀ : w₀.LandSubjectAt X a := hl.write_tuD (Write.reverse_tuD hwv hrv) hYX
        exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hm₀, htr, hx₀, hl₀, ha,
          fun h => h.write_in_m55A hw hwv hrv hYX hl₀.nonLink_m292A hC⟩

/-- A walk leaf's node is no mutable borrow. -/
theorem Value.WrapLeaf.notMB_m321A (lf : Value.WrapLeaf) (c : Value) :
    ∀ ℓ α₀ α τ_p_0 τ_p w, lf.node c ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  intro ℓ α₀ α τ_p_0 τ_p w he
  cases lf with
  | bot => simp [Value.WrapLeaf.node] at he
  | vml => simp [Value.WrapLeaf.node] at he
  | res => simp [Value.WrapLeaf.node] at he
  | arl => simp [Value.WrapLeaf.node] at he

/-- **Below a walk leaf, a folded spine is in activated content**: `⊥(some c)`, `VML` and
    `RL(false)` have no folded spine below them; below an `ARL` a folded spine enters its content. -/
theorem Value.WrapLeaf.spineBelow_m321A (lf : Value.WrapLeaf) (c : Value) (e : PathElem)
    (Y : PathElems) (hsp : (lf.node c).FoldedSpineAlong (e :: Y)) :
    (lf.node c).InArlArbContent (e :: Y) := by
  cases lf with
  | bot => cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse =>
        simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hsp
  | vml => cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse =>
        simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hsp
  | res => cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse =>
        simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hsp
  | arl α' τ_p' τ_c' β' X' =>
      cases e with
      | loan => exact ⟨[], Y, _, rfl, .base rfl rfl, .inr ⟨α', τ_p', τ_c', β', X', c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse =>
          simp [Value.WrapLeaf.node, Value.FoldedSpineAlong] at hsp

/-! ### Across a certified chain of header writes -/

/-- **The pull-back across one certified header write** (round m321A; the twin of
    `Value.TCPBack_m55A.same` for a fold whose header is raised): the exposure pulls back (spines
    by `Value.FoldedSpineAlong.hdr`, deep `⊥` forward by clause 4,
    `Value.BelowBotD.write_raise_m252B`, activated contents by `Value.InArlArbContent.hdr`); a
    borrow off the fold is the same node; a borrow above it has its content rewritten by the same
    header write, whose subjects pull back (`Value.LandSubjectAt.hdr_back_m132D`) and whose
    promise landing moves forward (the promise walk ignores fold headers,
    `Value.walkHeadEq_adtHdr_m224B`). -/
theorem Value.TCPBack_m55A.hdr_m321A {N : Lifetime → Prop} {E E' : Env} {v v₁ : Value}
    {Z : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool}
    (hr : Read v Z (.adt T n false (some (αs, θ)) τs vs ηs ζ φ))
    (hloc : Value.RaiseLocal_m224B D T n αs αs τs τs' vs ηs)
    (hw : Write v Z (.adt T n false (some (αs, θ)) τs' vs ηs ζ φ) v₁)
    (hC : Env.ChainSubTuD E E') : Value.TCPBack_m55A D N E E' v v₁ := by
  have hxs : Value.HdrStep (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ)) τs' vs ηs ζ φ) := ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  have hH : Value.WalkHeadEqTuD (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ)) τs' vs ηs ζ φ) := Value.walkHeadEq_adtHdr_m224B
  intro S ℓ α₀ α τ_p_0 τ_p w X a hm hx hl
  have hx₀ : v.ExposedMB D S :=
    ⟨Value.FoldedSpineAlong.hdr (Write.reverse_tuD hw hr) hw.readback hxs.symm hx.1,
      fun hb => hx.2.1 (hb.write_raise_m252B hw hr hloc), fun hi => hx.2.2 (hi.hdr hw hr hxs)⟩
  obtain ⟨y, hy, hk⟩ := Write.hdr_read hw hr hxs hm
  rcases hk with rfl | ⟨Z', rfl, hwy, hry⟩
  · refine .inr ⟨S, ℓ, α, τ_p_0, τ_p, w, X, a, hy, .inl rfl, hx₀, hl, .inl rfl, fun h => ?_⟩
    rcases h with h | h | h | h | hc
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · have h' : Value.PromiseLanded D E v₁ S w τ_p X a :=
        .inr (.inr (.inr (.inr (hc.hdr hw hr hxs))))
      exact h'.of_chain_m55A hC
  · cases Z' with
    | nil =>
        exfalso
        cases hwy with
        | base _ ho => cases ho
        | _ => contradiction
    | cons e Y =>
        obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD (Write.reverse_tuD hwy hry)
          (List.cons_ne_nil e Y)
        obtain ⟨c, c', hc, hwc, he⟩ := Write.cons_tuD hwy
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            simp only [Value.setChildTuD, Value.mutBorrow.injEq] at he
            obtain ⟨-, -, -, -, -, rfl⟩ := he
            have hrv : Read w₀ Y (.adt T n false (some (αs, θ)) τs vs ηs ζ φ) := by
              obtain ⟨c₂, hc₂, hrc⟩ := Read.cons_iff.mp hry
              simp only [Value.childAt, Option.some.injEq] at hc₂
              subst hc₂
              exact hrc
            have hl₀ : w₀.LandSubjectAt X a := Value.LandSubjectAt.hdr_back_m132D hwc hrv hxs hl
            refine .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hy, .inl rfl, hx₀, hl₀, .inl rfl,
              fun h => ?_⟩
            rcases h with ⟨S₁, S₂, B, hX, hst⟩ | hns | hbb | harl | hfc
            · exact .inl ⟨S₁, S₂, B, hX, hst.write_same_tuD hwc hrv hH⟩
            · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.hdr
                (Write.reverse_tuD hwc hrv) hwc.readback hxs.symm hs))
            · exact .inr (.inr (.inl (hbb.write_raise_m252B hwc hrv hloc)))
            · exact .inr (.inr (.inr (.inl (harl.hdr hwc hrv hxs))))
            · exact Value.PromiseLanded.of_chain_m55A
                (.inr (.inr (.inr (.inr (hfc.hdr hw hr hxs))))) hC
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **The pull-back along a certified chain of header writes** (`Value.HdrChainKB_m252B`, the
    chain part of a walk step's raise). -/
theorem Value.HdrChainKB_m252B.tcpBack_m321A {N : Lifetime → Prop} {E : Env} {r out : Value}
    (h : Value.HdrChainKB_m252B D r out) : Value.TCPBack_m55A D N E E r out := by
  induction h with
  | refl v => exact Value.TCPBack_m55A.refl (fun _ => Finset.Subset.refl _) v
  | step hr hl hw _ ih =>
      exact (Value.TCPBack_m55A.hdr_m321A hr hl hw fun _ => Finset.Subset.refl _).trans_m58A ih

/-! ### The steps of the walk -/

/-- **TCP-S across a W step of the post-phase walk** (round m321A, EL-4): the step's raise is its
    leaf write followed by a certified chain of header writes; across the leaf write by
    `Value.TCPBackT_m316A.leafWrite_m321A` (at the leaf: `⊥` / ARL no subject; `RL(false)` the
    de-reserved `RL(true)`'s soft twin at the same lifetime, landed before; a VML of hidden `ρ`
    inside a fold hiding its chain — the step's conjunct `Env.WalkLeafEncl_m286C` — and of
    unhidden `ρ` frozen by `Env.WalkLeafOk`, outside the gate since `Γ.frozen ⊆ Φ k`); along the
    chain by `Value.HdrChainKB_m252B.tcpBack_m321A`. The hidden lifetimes and anchor pairs are
    kept (`hH`, `hA`: `Env.PostWalkCarry`). No row. -/
theorem Env.TrackedCrossPromise.postWalkStepW_m321A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hs : Env.PostWalkStepW D Δ Γ Tr Ω Ω') (hH : Ω'.hidden = Ω.hidden)
    (hA : Ω'.anchors = Ω.anchors) (hΦ : ∀ k, Γ.frozen ⊆ Φ k)
    (h : Env.TrackedCrossPromise D L Φ Ω) : Env.TrackedCrossPromise D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK, hrw,
    -, hleaf, hencl, -, -, -, -, hwK, rfl, -⟩ := hs
  obtain ⟨K'', hwKK, hchK⟩ := hrw.hdrChainKB_m252B T n αs θ₀ τs τs vs vs' ηs ζ φ rfl rfl
  obtain ⟨r, hwr⟩ := read_write_exists hrK K''
  have hwl : Write root (Q ++ P) (lf.node c) r := Write.append hrK hwKK hwr
  have hch : Value.HdrChainKB_m252B D r out := hchK.lift hwr.readback (Write.overwrite hwr hwK)
  obtain ⟨hrc, hres⟩ := hrw.leaf_m289A
  have hru : Read root (Q ++ P) c := hrK.append hrc
  have hxH : ¬ (lf.node c).HoldsLiveRes := lf.not_holdsLiveRes_m252B c
  have hC : Env.ChainSubTuD Ω (Ω.update i out) :=
    Env.ChainSubTuD.of_perm (fun a => by rw [hH]) (fun p => by rw [hA])
  refine h.updateT_m321A hget (fun k hk _ _ => ?_) hC
  have hi : Ω.curFrame.bindings.length ≤ i := Env.curLen_le_of_outOffset_m312A hk
  refine Value.TCPBackT_m316A.trans_m321A (b := r) ?_
    ((hch.tcpBack_m321A (N := fun _ => False)).toT_m316A fun _ hf => hf.elim)
  refine Value.TCPBackT_m316A.leafWrite_m321A hwl hru (lf.notMB_m321A c)
    (fun e Y _ _ _ _ _ _ _ hsp => lf.spineBelow_m321A c e Y hsp)
    (fun e Y a hl => Value.WrapLeaf.belowBuried_m289A lf c hl) hxH ?_ hC
  intro S ℓ α₀ α τ_p_0 τ_p w₀ w Y a hW hm₀ hwv hrv hn ha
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
      have hh : a ∈ Ω.hidden := (hleaf hi).resolve_left fun hf => ha (hΦ k hf)
      have hfc := (hencl hi a τ_N rfl hh).write_at_m1w3 hwl
      rw [hW] at hfc
      have h' : Value.PromiseLanded D Ω r S w τ_p Y a := .inr (.inr (.inr (.inr hfc)))
      exact .inl (h'.of_chain_m55A hC)
  | res ℓ' α₀' τ_p' v_c vis β₀ β τ_f τs_l =>
      obtain rfl : a = α₀' := by
        rcases Value.LandSubjectAt.nil_cases hn with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
        · cases he
        · cases he
        · cases he
        · simp only [Value.WrapLeaf.node, Value.SoftNode] at hsn
          exact hsn.symm
      obtain ⟨α', rfl⟩ := hres ℓ' a τ_p' v_c vis β₀ β τ_f τs_l rfl
      refine .inr ⟨a, .inl (.inr ⟨ℓ', a, α', τ_p', v_c, vis, β₀, β, τ_f, τs_l, hrv, .inl rfl⟩), ha,
        fun hP => ?_⟩
      rw [hW] at hwl
      exact hP.write_at_m321A hwl hwv hrv (fun _ _ => hxH) hxH hC
  | arl α' τ_p' τ_c' β' X₀ =>
      exfalso
      rcases Value.LandSubjectAt.nil_cases hn with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hsn
      · cases he
      · cases he
      · cases he
      · simp [Value.WrapLeaf.node, Value.SoftNode] at hsn

/-- **TCP-S across a gated DEAD-RIGHT-F step** (round m321A): the written dead borrow has no
    folded spine below it and is neither a loan, a soft node nor a mutable borrow
    (`Value.TCPBack_m55A.deadEnd`). -/
theorem Env.TrackedCrossPromise.foldDeadRight_m321A {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (hfd : Env.FoldDeadRightAt D Δ Γ i Ω Ω')
    (hH : Ω'.hidden = Ω.hidden) (hA : Ω'.anchors = Ω.anchors)
    (h : Env.TrackedCrossPromise D L Φ Ω) : Env.TrackedCrossPromise D L Φ Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrM, hwP, -, -, -, -, -, rfl⟩ := hfd
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget' rfl hrM
  have hC : Env.ChainSubTuD Ω (Ω.update i out) :=
    Env.ChainSubTuD.of_perm (fun a => by rw [hH]) (fun p => by rw [hA])
  refine h.update_m55A (N := fun _ => False) hget (Value.TCPBack_m55A.deadEnd
    (Write.anchorField_m312A hk hrK hwP hwK) (hrK.append hrK₁) (fun e Y hs => ?_)
    (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he))
    (fun _ hs => by simp [Value.SoftNode] at hs) (fun _ _ _ _ _ _ he => by cases he) hC)
    (fun _ _ hf => hf.elim) hC
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse =>
      simp [Value.FoldedSpineAlong] at hs

/-- The ARL-LIFT wrapper `SL…SL(ARL(N))` is no mutable borrow. -/
theorem Value.shrWrapArl_notMB_m321A (α' β' : Option Lifetime) (τ_p' τ_c' X : BC.Ty) (N : Value) :
    ∀ (Ls : List (LoanId × Option Lifetime)) ℓ α₀ α τ_p_0 τ_p w,
      Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X N) ≠
        .mutBorrow ℓ α₀ α τ_p_0 τ_p w
  | [], _, _, _, _, _, _, he => by simp [Value.shrWrap_m117C] at he
  | (_, _) :: _, _, _, _, _, _, _, he => by simp [Value.shrWrap_m117C] at he

/-- **A mutable borrow below the ARL-LIFT wrapper `SL…SL(ARL(N))` is in the ARL's activated
    content** (the shared loans' children are shared loans or the ARL). -/
theorem Value.shrWrapArl_mbBelow_m321A (α' β' : Option Lifetime) (τ_p' τ_c' X : BC.Ty)
    (N : Value) : ∀ (Ls : List (LoanId × Option Lifetime)) (e : PathElem) (Y : PathElems)
      (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X N)) (e :: Y)
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X N)).InArlArbContent (e :: Y)
  | [], e, Y, _, _, _, _, _, _, hr => by
      obtain ⟨y, hy, -⟩ := Read.cons_iff.mp hr
      cases e with
      | loan => exact ⟨[], Y, _, rfl, .base rfl rfl, .inr ⟨α', τ_p', τ_c', β', X, N, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse =>
          simp [Value.shrWrap_m117C, Value.childAt] at hy
  | (ℓ₀, γ) :: Ls, e, Y, ℓ, α₀, α, τ_p_0, τ_p, w, hr => by
      obtain ⟨y, hy, hyY⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hy
          subst hy
          cases Y with
          | nil =>
              exact absurd (Read.det hyY (.base rfl rfl)).symm
                (Value.shrWrapArl_notMB_m321A α' β' τ_p' τ_c' X N Ls ℓ α₀ α τ_p_0 τ_p w)
          | cons e' Y' =>
              exact Value.InArlArbContent.prepend (by simp [Value.shrWrap_m117C, Value.childAt])
                (Value.shrWrapArl_mbBelow_m321A α' β' τ_p' τ_c' X N Ls e' Y' ℓ α₀ α τ_p_0 τ_p w
                  hyY)
      | var | deref | cycle | bot | field | ifThenElse =>
          simp [Value.shrWrap_m117C, Value.childAt] at hy

/-- **TCP-S across an ARL-LIFT step** (round m321A): the written `SL(…SL(ARL(N)))` by
    `Value.TCPBackT_m316A.leafWrite_m321A` (no subject at it, every borrow and subject below it in
    the ARL's activated content, `Value.shrWrapArl_buried_m289A`, `Value.shrWrapArl_mbBelow_m321A`). -/
theorem Env.TrackedCrossPromise.arlLift_m321A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hs : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω') (hH : Ω'.hidden = Ω.hidden)
    (hA : Ω'.anchors = Ω.anchors) (h : Env.TrackedCrossPromise D L Φ Ω) :
    Env.TrackedCrossPromise D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, Ls, α', β', τ_p', τ_c',
    X, f', -, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, -, -, -, rfl, -⟩ := hs
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) N :=
    .fieldAdt rfl hget' rfl hrN
  obtain ⟨hxl, hxb, hxH⟩ := Value.shrWrapArl_buried_m289A α' β' τ_p' τ_c' X N Ls
  have hC : Env.ChainSubTuD Ω (Ω.update i out) :=
    Env.ChainSubTuD.of_perm (fun a => by rw [hH]) (fun p => by rw [hA])
  exact h.updateT_m321A hget (fun _ _ _ _ => Value.TCPBackT_m316A.leafWrite_m321A
    (Write.anchorField_m312A hk hrK hwP hwK) (hrK.append hrK₁)
    (Value.shrWrapArl_notMB_m321A α' β' τ_p' τ_c' X N Ls)
    (fun e Y ℓ α₀ α τ_p_0 τ_p w hr _ =>
      Value.shrWrapArl_mbBelow_m321A α' β' τ_p' τ_c' X N Ls e Y ℓ α₀ α τ_p_0 τ_p w hr)
    (fun e Y a hl => .inr (hxb e Y a hl)) hxH
    (fun _ _ _ _ _ _ _ _ _ a _ _ _ _ hn _ => absurd hn (hxl a)) hC) hC

/-- **TCP-S across a step of the post-phase walk** (round m321A, EL-4): W
    (`Env.TrackedCrossPromise.postWalkStepW_m321A`), gated DEAD-RIGHT-F
    (`Env.TrackedCrossPromise.foldDeadRight_m321A`), ARL-LIFT
    (`Env.TrackedCrossPromise.arlLift_m321A`), at every family whose frozen sets contain the walk
    context's. No row. -/
theorem Env.TrackedCrossPromise.postWalkStep_m321A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') (hH : Ω'.hidden = Ω.hidden)
    (hA : Ω'.anchors = Ω.anchors) (hΦ : ∀ k, Γ.frozen ⊆ Φ k)
    (h : Env.TrackedCrossPromise D L Φ Ω) : Env.TrackedCrossPromise D L Φ Ω' := by
  rcases hs with hW | ⟨i, hfd, -⟩ | hAL | hAW | hRD | hFF | hRC
  · exact h.postWalkStepW_m321A hW hH hA hΦ
  · exact h.foldDeadRight_m321A hfd hH hA
  · exact h.arlLift_m321A hAL hH hA
  · /- round m332A: an AW step updates a current-frame binding, below every outer offset -/
    obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := hAW.rootData
    refine h.updateT_m321A hget (fun k hk => absurd hk ?_)
      (Env.ChainSubTuD.of_perm (fun a => by rw [hH]) (fun p => by rw [hA]))
    have hle : Ω.curFrame.bindings.length ≤ Call.Env.outOffset (k + 1) Ω :=
      show Ω.curFrame.bindings.length ≤ Ω.curFrame.bindings.length + _ from Nat.le_add_right _ _
    omega
  · /- round m391A: a RAISE-DR step updates a current-frame binding, below every outer offset -/
    obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := hRD.rootData
    refine h.updateT_m321A hget (fun k hk => absurd hk ?_)
      (Env.ChainSubTuD.of_perm (fun a => by rw [hH]) (fun p => by rw [hA]))
    have hle : Ω.curFrame.bindings.length ≤ Call.Env.outOffset (k + 1) Ω :=
      show Ω.curFrame.bindings.length ≤ Ω.curFrame.bindings.length + _ from Nat.le_add_right _ _
    omega
  · /- round m605B: an FF-NORM step updates a current-frame binding, below every outer offset -/
    obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := hFF.rootData
    refine h.updateT_m321A hget (fun k hk => absurd hk ?_)
      (Env.ChainSubTuD.of_perm (fun a => by rw [hH]) (fun p => by rw [hA]))
    have hle : Ω.curFrame.bindings.length ≤ Call.Env.outOffset (k + 1) Ω :=
      show Ω.curFrame.bindings.length ≤ Ω.curFrame.bindings.length + _ from Nat.le_add_right _ _
    omega
  · /- round m620A: an RC-W step updates a current-frame binding, below every outer offset -/
    obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := hRC.rootData
    refine h.updateT_m321A hget (fun k hk => absurd hk ?_)
      (Env.ChainSubTuD.of_perm (fun a => by rw [hH]) (fun p => by rw [hA]))
    have hle : Ω.curFrame.bindings.length ≤ Call.Env.outOffset (k + 1) Ω :=
      show Ω.curFrame.bindings.length ≤ Ω.curFrame.bindings.length + _ from Nat.le_add_right _ _
    omega

/-- **TCP-S along the post-phase walk** (round m321A): step by step, the hidden lifetimes and
    anchor pairs kept by `Env.PostWalkStep.carry`. -/
theorem Env.TrackedCrossPromise.postWalk_m321A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {L Φ : Nat → Finset Lifetime} {Ω Ω_w : Env}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hΦ : ∀ k, Γ.frozen ⊆ Φ k) (h : Env.TrackedCrossPromise D L Φ Ω) :
    Env.TrackedCrossPromise D L Φ Ω_w := by
  induction hwalk with
  | refl => exact h
  | tail hpre hstep ih =>
      obtain ⟨-, hinv₁, hfks₁, -⟩ := Env.postWalk_carry hpre hinv hfks
      obtain ⟨-, -, -, -, hh, ha, -⟩ := hstep.carry hinv₁ hfks₁
      exact ih.postWalkStep_m321A hstep hh ha hΦ

/-! ### The promise half at the walk's exit -/

/-- **TCP-S at the start of the post-phase walk, at the walk context's frozen set**
    (`Env.TrackedCrossPromise.walkStart_m316A`, `(Γ.endLifetimes Alpha).frozen = Γ.frozen`). -/
theorem Env.TrackedCrossPromise.walkStartE_m321A {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω)
    (hPS : Env.EndRunPromSafe_m333B D Δ (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen) Γ Alpha Ω) :
    Env.TrackedCrossPromise D (fun _ => Ω.hidden.toFinset)
      (fun _ => (Γ.endLifetimes Alpha).frozen) Ω'.dropDeadHidden := by
  have hfr : (Γ.endLifetimes Alpha).frozen = Γ.frozen := hgroup.killSet_frozen
  rw [hfr]
  exact Env.TrackedCrossPromise.walkStart_m316A hinv hgroup hchecked hmetadata hS hPS

/-- **The stored promise clause from TCP-S at `(H₀, Γ.frozen)`** at a walk state: the exit
    conversion `Env.PromiseLandedOuter.of_tcpHid_m285I` with `hidden_wf` there (hidden lifetimes
    neither live nor frozen) and the member fact. -/
theorem Env.PromiseLandedOuter.ofWalkTcp_m321A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {H₀ : Finset Lifetime} {Ω : Env}
    (h : Env.TrackedCrossPromise D (fun _ => H₀) (fun _ => Γ.frozen) Ω)
    (hc : Env.SimInvariantCore D Δ Γ Ω) (hmem : Env.MembersUnexposed_m210C D Γ Ω)
    (hsub : ∀ a, a ∈ Ω.hidden → a ∈ H₀) : Env.PromiseLandedOuter D Γ Ω :=
  Env.PromiseLandedOuter.of_tcpHid_m285I h hmem (fun c hl hh => hc.hiddenWf.not_live c hh hl)
    hsub hc.hiddenWf.hidden_not_frozen_m147D

/-- **`promise_landed` (stored clause) at the exit of the post-phase walk, from `sim_inv` at the
    End's entry** (round m321A, EL-4 + EL-5's promise half): the walk start
    (`Env.TrackedCrossPromise.walkStart_m316A`, TCP-S at `(H₀, Γ.frozen)`) carried along the walk
    (`Env.TrackedCrossPromise.postWalk_m321A`, no hypothesis), then the exit conversion with the
    member fact at the exit (`hmem`; B8's `houW`) and `hidden_wf` there. Its only open input is
    the promise-slot fact of the End run's arrivals (`hPS`, round m333B; the named propositions
    `hcov`, `hlive` before). -/
theorem Env.PromiseLandedOuter.walkExit_m321A {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Tr : Nat → Lifetime → Prop}
    {Ω Ω_f Ω' Ω_w : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω)
    (hPS : Env.EndRunPromSafe_m333B D Δ (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen) Γ Alpha Ω)
    (hstart : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden ∧
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha) Tr)
      Ω'.dropDeadHidden Ω_w)
    (hmem : Env.MembersUnexposed_m210C D (Γ.endLifetimes Alpha) Ω_w) :
    Env.PromiseLandedOuter D (Γ.endLifetimes Alpha) Ω_w := by
  obtain ⟨-, hc, -, -, hh, -⟩ := Env.postWalk_carry hwalk hstart.1 hstart.2
  refine Env.PromiseLandedOuter.ofWalkTcp_m321A
    ((Env.TrackedCrossPromise.walkStartE_m321A hinv hgroup hchecked
      hmetadata hS hPS).postWalk_m321A hwalk hstart.1 hstart.2 fun _ => Finset.Subset.refl _)
    hc hmem fun a ha => Env.walkStart_hidden_m316A hchecked hmetadata a ?_
  rw [← hh]
  exact ha

end BorrowCheck.LLBCA

end
