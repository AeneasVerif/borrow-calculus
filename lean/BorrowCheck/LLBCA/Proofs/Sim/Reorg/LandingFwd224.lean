module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetOne
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SkelKit

/-!
# The stored landing clauses across a same-shape rewrite that changes an anchor's type (round m224B)

`Env.LoansLandedOuter.update_same_m98I` and `Env.PromiseLandedOuter.update_same_m203A` transport the
two stored landing clauses across a same-shape rewrite that keeps what a typing anchor reads
(`Value.AnchorHeadEqTuD`). Their proofs read `Value.AnchorHeadEqTuD` only to carry two facts
FORWARD at the written node: deep below `⊥` (`Value.BelowBotD`) and activated content
(`Value.InArlArbContent`), at the binding's root and inside the content of a borrow above the
written node. `Value.HeadFwd_m224B` is exactly that, and the twins `…update_fwd_m224B` take it in
place of `Value.AnchorHeadEqTuD`. Instances:
* the same head (`Value.HeadFwd_m224B.of_same`);
* an anchor-type change up to the `⊥`-skeleton (`Value.HeadFwd_m224B.of_skel`): the End exit's
  LOWER (`Value.headSkel_adtHeader_tuD`) and ActLOWER (`Value.headSkel_arlFuture_tuD`);
* a header RAISE of a folded value under the anchor-local clause `Value.RaiseLocal_m224B`
  (`Value.HeadFwd_m224B.raise`): the fold pass's RAISE (`Env.RaiseStepOuter_m174C`, clause 4 of
  its certificate).

Proof-only; no rule, invariant or top-level statement is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## The forward transport at a written node -/

/-- Proof-only (round m224B): **writing `x` over `n` carries deep `⊥` and activated content
    forward**, at every value containing the write (the binding's root, or the content of a
    borrow above the written node). -/
def Value.HeadFwd_m224B (D : BC.DeclCtx) (n x : Value) : Prop :=
  ∀ (r r' : Value) (W S : PathElems), Write r W x r' → Read r W n →
    (r.BelowBotD D S → r'.BelowBotD D S) ∧ (r.InArlArbContent S → r'.InArlArbContent S)

/-- A same-shape rewrite keeping the anchors' types carries them forward. -/
theorem Value.HeadFwd_m224B.of_same {n x : Value} (hH : Value.WalkHeadEqTuD n x)
    (hA : Value.AnchorHeadEqTuD n x) : Value.HeadFwd_m224B D n x :=
  fun _ _ _ _ hw hr => ⟨fun h => h.write_same_tuD hw hr hH hA, fun h => h.write_same_tuD hw hr hH hA⟩

/-- A same-shape rewrite changing the anchors' types up to their `⊥`-skeleton carries them
    forward (LOWER, ActLOWER). -/
theorem Value.HeadFwd_m224B.of_skel {n x : Value} (hH : Value.WalkHeadEqTuD n x)
    (hA : Value.AnchorHeadSkelTuD n x) : Value.HeadFwd_m224B D n x :=
  fun _ _ _ _ hw hr => ⟨fun h => h.write_skel_tuD hw hr hH hA, fun h => h.write_skel_tuD hw hr hH hA⟩

/-! ## The landing subjects and the two stored clauses -/

/-- **A landing subject after a rewrite carrying deep `⊥` forward** (the twin of
    `Value.LandSubjectAt.write_back_same_tuD` with `Value.HeadFwd_m224B` for
    `Value.AnchorHeadEqTuD`). -/
theorem Value.LandSubjectAt.write_back_fwd_m224B {E : Env} {root root' x n : Value}
    {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hF : Value.HeadFwd_m224B D n x)
    (hL : x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀) (hS : x.SoftNode α₀ → n.SoftNode α₀)
    (h : root'.LandSubjectAt P α₀) :
    root.LandSubjectAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  refine ⟨?_, fun hl => ?_⟩
  · rcases h with h | h
    · obtain ⟨m, hrm, hm⟩ := h.split_tuD
      obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
      rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · exact .inl (Value.HardLoanAt.of_read_tuD hrm' (hL hm))
      · exact .inl (Value.HardLoanAt.of_read_tuD hrm' hm)
      · exact .inl (Value.HardLoanAt.of_read_tuD hrm' (hm.fwd_tuD hwZ hZ))
    · obtain ⟨m, hrm, hm⟩ := Value.softLoanAt_iff.mp h
      obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
      refine .inr (Value.softLoanAt_iff.mpr ⟨m', hrm', ?_⟩)
      rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · exact hS hm
      · exact hm
      · exact hm.fwd_tuD hwZ hZ
  · rcases hl with hns | hbb | harl | hfc
    · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
    · exact .inr (.inl ((hF _ _ _ _ hw hr).1 hbb))
    · exact .inr (.inr (.inl ((hF _ _ _ _ hw hr).2 harl)))
    · exact .inr (.inr (.inr (hfc.write_same_tuD hw hr hH)))

/-- **Promise landing across a rewrite in the borrow's content carrying deep `⊥` forward** (the
    twin of `Value.PromiseLanded.write_same_in_m55A`). -/
theorem Value.PromiseLanded.write_fwd_in_m224B {E E' : Env} {root out x n w₀ w : Value}
    {W S Y X : PathElems} {τ : BC.Ty} {a : Lifetime} (h : Value.PromiseLanded D E root S w₀ τ X a)
    (hw : Write root W x out) (hr : Read root W n) (hwv : Write w₀ Y x w) (hrv : Read w₀ Y n)
    (hH : Value.WalkHeadEqTuD n x) (hF : Value.HeadFwd_m224B D n x)
    (hH' : Value.WalkHeadEqTuD x n) (hC : Env.ChainSubTuD E E') :
    Value.PromiseLanded D E' out S w τ X a := by
  rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hc
  · exact .inl ⟨S₁, S₂, B, rfl, hst.write_same_tuD hwv hrv hH⟩
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_same_tuD hs
      (Write.reverse_tuD hwv hrv) hwv.readback hH'))
  · exact .inr (.inr (.inl ((hF _ _ _ _ hwv hrv).1 hbb)))
  · exact .inr (.inr (.inr (.inl ((hF _ _ _ _ hwv hrv).2 harl))))
  · have h' : Value.PromiseLanded D E out S w τ X a :=
      .inr (.inr (.inr (.inr (hc.write_same_tuD hw hr hH))))
    exact h'.of_chain_m55A hC

/-- **The promise pull-back across a rewrite carrying deep `⊥` forward** (the twin of
    `Value.TCPBack_m55A.same` with `Value.HeadFwd_m224B` for `Value.AnchorHeadEqTuD`). -/
theorem Value.TCPBack_m55A.fwd_m224B {N : Lifetime → Prop} {E E' : Env} {root out x n : Value}
    {W : PathElems} (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hF : Value.HeadFwd_m224B D n x)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α', n = .mutBorrow ℓ α₀ α' τ_p_0 τ_p w ∧ (α = α' ∨ α = none))
    (hL : ∀ a, x.HardLoanAt [] a → n.HardLoanAt [] a) (hS : ∀ a, x.SoftNode a → n.SoftNode a)
    (hC : Env.ChainSubTuD E E') : Value.TCPBack_m55A D N E E' root out := by
  intro S ℓ α₀ α τ_p_0 τ_p w X a hm hx hl
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hx₀ : root.ExposedMB D S :=
    ⟨Value.FoldedSpineAlong.write_same_tuD hx.1 hwr hrx hH',
      fun hb => hx.2.1 ((hF _ _ _ _ hw hr).1 hb),
      fun hi => hx.2.2 ((hF _ _ _ _ hw hr).2 hi)⟩
  obtain ⟨m', hrm, hk⟩ := Write.read_same_tuD hwr hrx hH'.1 hm
  rcases hk with ⟨-, hxe, hmn⟩ | rfl | ⟨Z, hWZ, hZ, hwZ⟩
  · obtain ⟨α', hn, hα⟩ := hmb ℓ α₀ α τ_p_0 τ_p w hxe.symm
    rw [hmn, hn] at hrm
    exact .inr ⟨S, ℓ, α', τ_p_0, τ_p, w, X, a, hrm, hα, hx₀, hl, .inl rfl,
      fun h => h.write_same_out_m55A hw hr hH hC⟩
  · exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w, X, a, hrm, .inl rfl, hx₀, hl, .inl rfl,
      fun h => h.write_same_out_m55A hw hr hH hC⟩
  · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
    subst hWZ
    cases Z with
    | nil => exact absurd rfl hZ
    | cons e Y =>
        obtain ⟨c, c', hc, hwc, he⟩ := Write.cons_tuD hwZ
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            simp only [Value.setChildTuD, Value.mutBorrow.injEq] at he
            obtain ⟨-, -, -, -, -, rfl⟩ := he
            obtain ⟨d, hd, hdx⟩ := Read.split hrx
            obtain rfl := Read.det hd hm
            obtain ⟨c₂, hc₂, hrwx⟩ := Read.cons_iff.mp hdx
            simp only [Value.childAt, Option.some.injEq] at hc₂
            subst hc₂
            have hwv := Write.reverse_tuD hwc hrwx
            have hrv := hwc.readback
            obtain ⟨hl₀, -⟩ := Value.LandSubjectAt.write_back_fwd_m224B (D := D) (E := E) hwv hrv
              hH hH' hF (hL a) (hS a) hl
            exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, _, X, a, hrm, .inl rfl, hx₀, hl₀, .inl rfl,
              fun h => h.write_fwd_in_m224B hw hr hwv hrv hH hF hH' hC⟩
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **`loans_landed` (stored clause) across a rewrite carrying deep `⊥` forward** (the twin of
    `Env.LoansLandedOuter.update_same_m98I` with `Value.HeadFwd_m224B`). -/
theorem Env.LoansLandedOuter.update_fwd_m224B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x n : Value} {W : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hH₁ : Value.WalkHeadEqTuD n x) (hH₂ : Value.WalkHeadEqTuD x n)
    (hF : Value.HeadFwd_m224B D n x)
    (hL : ∀ α₀, x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀)
    (hS : ∀ α₀, x.SoftNode α₀ → n.SoftNode α₀)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i out) := by
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := hc.imp (hH α₀).mp id
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    obtain ⟨hl₀, hlift⟩ := Value.LandSubjectAt.write_back_fwd_m224B (E := Ω.update j out) hw hr
      hH₁ hH₂ hF (hL α₀) (hS α₀) hl
    exact hlift ((h j x' root P α₀ hget hl₀ hle₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hle₀ hc₀).of_chain_kst (hC α₀)

/-- **`promise_landed` (stored clause) across a rewrite carrying deep `⊥` forward** (the twin of
    `Env.PromiseLandedOuter.update_same_m203A` with `Value.HeadFwd_m224B`). -/
theorem Env.PromiseLandedOuter.update_fwd_m224B {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {b : Binder} {root out x n : Value} {W : PathElems}
    (h : Env.PromiseLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hH₁ : Value.WalkHeadEqTuD n x) (hH₂ : Value.WalkHeadEqTuD x n)
    (hF : Value.HeadFwd_m224B D n x)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α', n = .mutBorrow ℓ α₀ α' τ_p_0 τ_p w ∧ (α = α' ∨ α = none))
    (hL : ∀ α₀, x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀)
    (hS : ∀ α₀, x.SoftNode α₀ → n.SoftNode α₀)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedOuter D Γ (Ω.update i out) := by
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrd hle hsub hexp hl hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := hc.imp (hH a).mp id
  have hsub₀ : ∀ α', (α = α' ∨ α = none) → Env.PromiseSubject Γ Ω j α₀ α' := by
    intro α' hα
    rcases hsub with (h0 | ⟨b', rfl, hb'⟩) | ⟨-, h1 | ⟨b', rfl, hb'⟩⟩
    · exact .inl (.inl ((hH α₀).mp h0))
    · rcases hα with rfl | hα
      · exact .inl (.inr ⟨b', rfl, (hH b').mp hb'⟩)
      · cases hα
    · exact .inr ⟨hle₀, .inl h1⟩
    · rcases hα with rfl | hα
      · exact .inr ⟨hle₀, .inr ⟨b', rfl, hb'⟩⟩
      · cases hα
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    rcases Value.TCPBack_m55A.fwd_m224B (N := fun _ => False) hw hr hH₁ hH₂ hF hmb hL hS hC
        S ℓ α₀ α τ_p_0 τ_p w X a hrd hexp hl with
      hpl | ⟨S₀, ℓ', α', τ₁, τ₂, w₀, X₀, a₀, hrd₀, hα, hexp₀, hl₀, ha₀, htr⟩
    · exact hpl
    · obtain rfl : a₀ = a := ha₀.resolve_right id
      exact htr (h j x' root S₀ ℓ' α₀ α' τ₁ τ₂ w₀ X₀ a₀ hget hrd₀ hle₀ (hsub₀ α' hα) hexp₀ hl₀
        hc₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrd hle₀ (hsub₀ α (.inl rfl)) hexp hl
      hc₀).of_chain_m55A hC

/-- **Both stored landing clauses across a rewrite carrying deep `⊥` forward, of a node that is
    no landing subject and no mutable borrow** (round m224B: the End exit's LOWER and ActLOWER,
    the fold pass's RAISE). -/
theorem Env.landingPair_fwd_m224B {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root out x n : Value} {W : PathElems} (hll : Env.LoansLandedOuter D Γ Ω)
    (hpl : Env.PromiseLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hH₁ : Value.WalkHeadEqTuD n x) (hH₂ : Value.WalkHeadEqTuD x n)
    (hF : Value.HeadFwd_m224B D n x)
    (hxL : ∀ a, ¬ x.HardLoanAt [] a) (hxS : ∀ a, ¬ x.SoftNode a)
    (hxm : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i out) ∧ Env.PromiseLandedOuter D Γ (Ω.update i out) :=
  ⟨hll.update_fwd_m224B hget hw hr hH₁ hH₂ hF (fun a h => absurd h (hxL a))
      (fun a h => absurd h (hxS a)) hH hA,
    hpl.update_fwd_m224B hget hw hr hH₁ hH₂ hF
      (fun ℓ α₀ α τ_p_0 τ_p w he => absurd he (hxm ℓ α₀ α τ_p_0 τ_p w))
      (fun a h => absurd h (hxL a)) (fun a h => absurd h (hxS a)) hH hA⟩

/-! ## A spine-cutting write at a landing subject's own position (DEMOTE) -/

/-- **A typing anchor AT the written position** is kept, with the written node (its own position
    is strictly below the anchor's container, which the write keeps). -/
theorem Value.TypeAnchor.write_at_m224B {root root' x v : Value} {W : PathElems} {τ : BC.Ty}
    (h : root.TypeAnchor D W v τ) (hw : Write root W x root')
    (hxH : x.HoldsLiveRes → ∀ n, Read root W n → n.HoldsLiveRes) :
    root'.TypeAnchor D W x τ := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  have hlt : ∀ (Z : PathElems), Z ≠ [] → W = Q₀ ++ Z → ¬ W <+: Q₀ := fun Z hZ hWZ hp => by
    have h₁ := hp.length_le
    rw [hWZ, List.length_append] at h₁
    have h₂ : Z.length ≠ 0 := fun h₀ => hZ (List.eq_nil_of_length_eq_zero h₀)
    omega
  have hW₀ : ¬ W <+: Q₀ := by
    rcases hcase with ⟨k, -, -, -, -, -, -, -, -, -, -, hQ, -⟩ | ⟨-, -, -, -, -, hQ, -⟩ |
        ⟨-, -, -, -, -, -, hQ, -⟩
    · exact hlt _ (List.cons_ne_nil _ _) hQ
    · exact hlt _ (List.cons_ne_nil _ _) hQ
    · exact hlt _ (List.cons_ne_nil _ _) hQ
  have hsp' : root'.FoldedSpineAlong Q₀ :=
    Value.FoldedSpineAlong.write_tuD hsp hw fun e Y he => hW₀ ⟨e :: Y, he.symm⟩
  refine ⟨Q₀, hsp', hw.readback, ?_⟩
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, hτe⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, hτe⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrK hW₀
    obtain ⟨vs', rfl⟩ : ∃ vs', n' = .adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨vs, rfl⟩
      · exact Write.adt_fwd_tuD hwZ hZ
    exact .inl ⟨k, T, n, αs, θ₀, τs, vs', ηs, ζ, φ, T_d, rfl, hrn', hT, hτ⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrB hW₀
    obtain ⟨c', rfl⟩ : ∃ c', n' = .activatedResBorrow α τ_p β τ_f c' := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨c, rfl⟩
      · exact Write.arb_fwd_tuD hwZ hZ
    exact .inr (.inl ⟨α, τ_p, β, τ_f, c', rfl, hrn', hτe⟩)
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrL hW₀
    obtain ⟨c₁, rfl, hc₁, hres₁⟩ : ∃ c₁, n' = .activatedResLoan α τ_p τ_c β τ_f c₁ ∧
        c₁.FoldedSpineAlong [.loan] ∧ ¬ c₁.HoldsLiveRes := by
      rcases hn' with rfl | ⟨Z, hWZ, hZ, hwZ⟩
      · exact ⟨c, rfl, hcs, hres⟩
      · cases Z with
        | nil => exact absurd rfl hZ
        | cons e Z =>
            obtain ⟨c₀, c', hc, hwc, rfl⟩ := Write.cons_tuD hwZ
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                refine ⟨c', rfl, ?_⟩
                cases Z with
                | nil => simp at hWZ
                | cons e₁ Z =>
                    refine ⟨(Write.foldedSpineAlong_single hwc .loan).mpr hcs,
                      fun h => hres (Write.holdsLiveRes_back hwc (fun hx n hn => ?_) h)⟩
                    refine hxH hx n ?_
                    rw [hWZ]
                    exact hrL.append (Read.cons_iff.mpr ⟨_, rfl, hn⟩)
            | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc
    exact .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c₁, rfl, hrn', hc₁, hres₁, hτe⟩)

/-- **Deep below `⊥` AT the written position is kept** by a write keeping the head the landing
    walk reads at its end (`Value.HeadKeptTuD`) and holding a live reservation only if the
    replaced node does: a walk ending above the position passes only ancestors of it. -/
theorem Value.BelowBotD.write_at_m224B {root root' x n : Value} {W : PathElems}
    (h : root.BelowBotD D W) (hw : Write root W x root') (hr : Read root W n)
    (hK : Value.HeadKeptTuD true n x) (hxH : x.HoldsLiveRes → n.HoldsLiveRes) :
    root'.BelowBotD D W := by
  obtain ⟨Q, v, τ, S₁, S₂, A, hW, hanc, hst⟩ := h
  have hrQ : Read root Q v := by obtain ⟨_, -, hrQ, -⟩ := hanc; exact hrQ
  have hxH' : x.HoldsLiveRes → ∀ m, Read root W m → m.HoldsLiveRes := fun hx m hm => by
    obtain rfl := Read.det hr hm
    exact hxH hx
  by_cases hWQ : W <+: Q
  · obtain ⟨T, rfl⟩ := hWQ
    have hl := congrArg List.length hW
    simp only [List.length_append] at hl
    obtain rfl : T = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : S₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : S₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [List.append_nil] at hanc hrQ
    obtain rfl := Read.det hrQ hr
    refine ⟨W, x, τ, [], [], A, by simp, hanc.write_at_m224B hw hxH', ?_⟩
    exact hst.write_tuD (W := []) (.base rfl rfl) (fun e Y he => by simp at he)
      (fun _ m hm => by
        obtain rfl := Read.det hm (.base rfl rfl)
        exact hK)
      (fun _ hx m hm => by
        obtain rfl := Read.det hm (.base rfl rfl)
        exact hxH hx)
  · obtain ⟨v', hanc', hv'⟩ := hanc.write_tuD hw hWQ hxH'
    refine ⟨Q, v', τ, S₁, S₂, A, hW, hanc', ?_⟩
    rcases hv' with rfl | ⟨Z, hZ, -, hwZ⟩
    · exact hst
    · have hZ' : Z = S₁ ++ S₂ := by
        rw [hZ, List.append_assoc] at hW
        exact List.append_cancel_left hW
      refine hst.write_tuD hwZ (fun e Y he => ?_) (fun _ m hm => ?_) (fun _ hx m hm => ?_)
      · have hl := congrArg List.length hZ'
        rw [he] at hl
        simp only [List.length_append, List.length_cons] at hl
        omega
      · obtain rfl := Read.det hr (hZ ▸ hrQ.append hm)
        exact hK
      · obtain rfl := Read.det hr (hZ ▸ hrQ.append hm)
        exact hxH hx

/-- Activated content AT the written position is kept (the activated node is a strict ancestor). -/
theorem Value.InArlArbContent.write_at_m224B {root root' x : Value} {W : PathElems}
    (h : root.InArlArbContent W) (hw : Write root W x root') : root'.InArlArbContent W := by
  obtain ⟨Q₀, R, u, hW, hru, hu⟩ := h
  have hW₀ : ¬ W <+: Q₀ := fun h' => by
    have hl := h'.length_le
    rw [hW] at hl
    simp only [List.length_append, List.length_cons] at hl
    omega
  obtain ⟨u', hru', hu'⟩ := Write.read_not_below_tuD hw hru hW₀
  refine ⟨Q₀, R, u', hW, hru', ?_⟩
  rcases hu' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact hu
  · rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
    · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hwZ hZ
      exact .inl ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hwZ hZ
      exact .inr ⟨_, _, _, _, _, _, rfl⟩

/-- The hiding-chain fold AT the written position is kept (the fold is a strict ancestor). -/
theorem Value.InsideFoldedHidingChainAlong.write_at_m224B {E : Env} {root root' x : Value}
    {W : PathElems} {α₀ : Lifetime} (h : root.InsideFoldedHidingChainAlong E W α₀)
    (hw : Write root W x root') : root'.InsideFoldedHidingChainAlong E W α₀ := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hW, hr, hη⟩ := h
  have hW₀ : ¬ W <+: Q := fun h' => by
    have hl := h'.length_le
    rw [hW] at hl
    simp only [List.length_append, List.length_cons] at hl
    omega
  obtain ⟨u', hru', hu'⟩ := Write.read_not_below_tuD hw hr hW₀
  rcases hu' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hW, hru', hη⟩
  · obtain ⟨υs', rfl⟩ := Write.adt_fwd_tuD hwZ hZ
    exact ⟨Q, e, S, T, n, αs, τs, υs', ηs, ζ, φ, hW, hru', hη⟩

/-- **Landing AT the written position is kept** by a write keeping the walk's end head and
    holding no new live reservation. -/
theorem Value.LandedAt.write_at_m224B {E : Env} {root root' x n : Value} {W : PathElems}
    {α₀ : Lifetime} (h : root.LandedAt D E W α₀) (hw : Write root W x root') (hr : Read root W n)
    (hK : Value.HeadKeptTuD true n x) (hxH : x.HoldsLiveRes → n.HoldsLiveRes) :
    root'.LandedAt D E W α₀ := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hr)
      fun e Y he => by
        have hl := congrArg List.length he
        simp at hl)
  · exact .inr (.inl (hbb.write_at_m224B hw hr hK hxH))
  · exact .inr (.inr (.inl (harl.write_at_m224B hw)))
  · exact .inr (.inr (.inr (hfc.write_at_m224B hw)))

/-- **Promise landing at the written position inside the borrow's content** (the subject is the
    written node). -/
theorem Value.PromiseLanded.writeAt_m224B {E E' : Env} {root root' w w' x u : Value}
    {S Z : PathElems} {τ_p : BC.Ty} {a : Lifetime}
    (h : Value.PromiseLanded D E root S w τ_p Z a) (hw : Write w Z x w') (hr : Read w Z u)
    (hK : Value.HeadKeptTuD true u x) (hxH : ¬ x.HoldsLiveRes)
    (hroot : root.InsideFoldedHidingChainAlong E (S ++ .deref :: Z) a →
      root'.InsideFoldedHidingChainAlong E' (S ++ .deref :: Z) a) :
    Value.PromiseLanded D E' root' S w' τ_p Z a := by
  rcases h with ⟨S₁, S₂, B, hZ, hst⟩ | hns | hbb | harl | hfc
  · refine .inl ⟨S₁, S₂, B, hZ, hst.write_tuD hw (fun e Y he => ?_) (fun _ m hm => ?_)
      (fun _ hx => absurd hx hxH)⟩
    · have hl := congrArg List.length hZ
      rw [he] at hl
      simp only [List.length_append, List.length_cons] at hl
      omega
    · obtain rfl := Read.det hr hm
      exact hK
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD hs (Write.reverse_tuD hw hr)
      fun e Y he => by
        have hl := congrArg List.length he
        simp at hl))
  · exact .inr (.inr (.inl (hbb.write_at_m224B hw hr hK fun hx => absurd hx hxH)))
  · exact .inr (.inr (.inr (.inl (harl.write_at_m224B hw))))
  · exact .inr (.inr (.inr (.inr (hroot hfc))))

/-- **`loans_landed` (stored clause) across a spine-cutting write whose node may be a landing
    subject**, a subject of the old node (`hxl`) at the same position (round m224B; the twin of
    `Env.LoansLandedOuter.updateCut_m98I`, whose node is no subject): the subjects strictly below
    the node are off every spine; the node's own subject is the old node's, landed in place
    (`Value.LandedAt.write_at_m224B`); the others are the old binding's. -/
theorem Env.LoansLandedOuter.updateCutAt_m224B {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root new x old : Value} {Q : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hrd : Read root Q old) (hwr : Write root Q x new)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxl : ∀ a, x.LandSubjectAt [] a → old.LandSubjectAt [] a)
    (hK : Value.HeadKeptTuD true old x) (hxH : ¬ x.HoldsLiveRes)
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
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hQP : Q <+: P
    · obtain ⟨T, rfl⟩ := hQP
      cases T with
      | nil =>
          rw [List.append_nil] at hlP ⊢
          obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hlP
          obtain rfl := Read.det hrm hwr.readback
          have hl₀ : root.LandSubjectAt Q α₀ := Value.LandSubjectAt.of_read_tuD hrd (hxl α₀ hm)
          exact ((h j x' root Q α₀ hget hl₀ hle₀ hc₀).write_at_m224B hwr hrd hK
            fun hx => absurd hx hxH).of_chain_kst (hC α₀)
      | cons e Y =>
          exact .inl fun hs => hxS e Y
            (((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2)
    · have hl₀ : root.LandSubjectAt P α₀ :=
        Value.LandSubjectAt.write_tuD hlP (Write.reverse_tuD hwr hrd) hQP
      exact ((h j x' root P α₀ hget hl₀ hle₀ hc₀).writeNH_m13 hwr hrd hQP hxH).of_chain_kst (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hlP hle₀ hc₀).of_chain_kst (hC α₀)

/-- **`promise_landed` (stored clause) across a spine-cutting write whose node may be a landing
    subject** (round m224B; the twin of `Env.PromiseLandedOuter.updateCut_m98I`): as there, with
    the node's own subject inside a borrow's content promise-landed in place
    (`Value.PromiseLanded.writeAt_m224B`). -/
theorem Env.PromiseLandedOuter.updateCutAt_m224B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root new x old : Value} {Q : PathElems} (h : Env.PromiseLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root Q old) (hw : Write root Q x new)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxl : ∀ a, x.LandSubjectAt [] a → old.LandSubjectAt [] a)
    (hK : Value.HeadKeptTuD true old x) (hxH : ¬ x.HoldsLiveRes)
    (hxm : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedOuter D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle hsub hexp hlX ha
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, h'⟩
    · exact .inl (.inl ((hH _).mp hh₀))
    · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
    · exact .inr ⟨hcur ▸ hj, h'⟩
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have ha₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := ha.imp (hH _).mp id
  by_cases hji : j ≠ i
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle₀ hsub₀ hexp hlX ha₀).of_chain (hC a)
  obtain rfl : j = i := Classical.byContradiction hji
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  subst hb'
  by_cases hQS : Q <+: S
  · -- at or below the slot: `x` is no borrow, and nothing below it is exposed
    exfalso
    obtain ⟨S', rfl⟩ := hQS
    obtain ⟨m, hm, hmS⟩ := Read.split hrS
    obtain rfl := Read.det hm hw.readback
    cases S' with
    | nil => exact hxm _ _ _ _ _ _ (Read.det hmS (.base rfl rfl)).symm
    | cons e Y =>
        exact hxS e Y ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hexp.1).2
  by_cases hSQ : S <+: Q
  · obtain ⟨Z, rfl⟩ := hSQ
    obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split hw
    obtain rfl := Read.det hw₂.readback hrS
    cases Z with
    | nil => exact absurd ⟨[], by simp⟩ hQS
    | cons e Z' =>
    obtain ⟨w₀, rfl, hwZ, rfl⟩ := Write.cons_inv_mutBorrow hw₁
    obtain ⟨n₂, hn₂, hrold⟩ := Read.split hr
    obtain rfl := Read.det hn₂ hr₁
    obtain ⟨c, hc, hrold'⟩ := Read.cons_iff.mp hrold
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    have hSlt : ∀ e Y, S ≠ (S ++ .deref :: Z') ++ e :: Y := fun e Y he => by
      have := congrArg List.length he
      simp at this
    have hQS' : ¬ (S ++ .deref :: Z') <+: S := fun hp => by
      have := hp.length_le
      simp only [List.length_append, List.length_cons] at this
      omega
    have hexp₀ : root.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr) hSlt,
        fun hbb => hexp.2.1 (hbb.write_tuD hw hQS' fun hx => absurd hx hxH),
        fun harl => hexp.2.2 (harl.write_tuD hw hQS')⟩
    by_cases hZX : Z' <+: X
    · obtain ⟨X', rfl⟩ := hZX
      cases X' with
      | nil =>
          rw [List.append_nil] at hlX ⊢
          obtain ⟨m, hrm, hm⟩ := Value.LandSubjectAt.split_tuD hlX
          obtain rfl := Read.det hrm hwZ.readback
          have hl₀ : w₀.LandSubjectAt Z' a := Value.LandSubjectAt.of_read_tuD hrold' (hxl a hm)
          have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w₀ Z' a hget hr₁ hle₀ hsub₀ hexp₀ hl₀ ha₀
          exact (hp.writeAt_m224B hwZ hrold' hK hxH fun hfc => hfc.write_at_m224B hw).of_chain
            (hC a)
      | cons e₁ Y =>
          exact .inr (.inl fun hs => hxS e₁ Y
            ((Value.FoldedSpineAlong.append_iff_tuD hwZ.readback).mp hs).2)
    · have hl₀ : w₀.LandSubjectAt X a :=
        Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX
      have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hr₁ hle₀ hsub₀ hexp₀ hl₀ ha₀
      refine (hp.writeContentNH_m13 hwZ hrold' hZX hxH fun hfc => hfc.write_tuD hw ?_).of_chain
        (hC a)
      intro hp'
      exact hZX (List.cons_prefix_cons.mp ((List.prefix_append_right_inj S).mp hp')).2
  · have hoff : ∀ Y, ¬ Q <+: S ++ Y := fun Y hp => by
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append S Y) with h' | h'
      · exact hQS h'
      · exact hSQ h'
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) hrS hQS
    rcases hn' with rfl | ⟨Z, he, -, -⟩
    swap
    · exact absurd ⟨Z, he.symm⟩ hSQ
    have hexp₀ : root.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr)
          fun e Y he => hQS ⟨e :: Y, he.symm⟩,
        fun hbb => hexp.2.1 (hbb.write_tuD hw hQS fun hx => absurd hx hxH),
        fun harl => hexp.2.2 (harl.write_tuD hw hQS)⟩
    have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w X a hget hrn' hle₀ hsub₀ hexp₀ hlX ha₀
    refine (?_ : Value.PromiseLanded D Ω new S w τ_p X a).of_chain (hC a)
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr (hp.write_tuD hw (hoff _)))))

/-! ## A write inside the content of an activated node (WRAP-V) -/

/-- Proof-only (round m224B): an activated reserved borrow or loan. -/
def Value.IsActNode_m224B (u : Value) : Prop :=
  (∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
    u = .activatedResBorrow α τ_p β τ_f c) ∨
  (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
    u = .activatedResLoan α τ_p τ_c β τ_f c)

/-- A node with a stored type is an activated node. -/
theorem Value.IsActNode_m224B.of_actStored {u : Value} {τ : BC.Ty} (h : u.actStored = some τ) :
    u.IsActNode_m224B := by
  cases u with
  | activatedResBorrow => exact .inl ⟨_, _, _, _, _, rfl⟩
  | activatedResLoan => exact .inr ⟨_, _, _, _, _, _, rfl⟩
  | _ => simp [Value.actStored] at h

/-- An activated node read at `Q` is still one after a write in its content. -/
theorem Value.IsActNode_m224B.read_write {root root' x u : Value} {Q P : PathElems}
    (hru : Read root Q u) (hact : u.IsActNode_m224B) (hw : Write root (Q ++ .loan :: P) x root') :
    ∃ u', Read root' Q u' ∧ u'.IsActNode_m224B := by
  have hW₀ : ¬ (Q ++ .loan :: P) <+: Q := fun hp => by
    have hl := hp.length_le
    simp only [List.length_append, List.length_cons] at hl
    omega
  obtain ⟨u', hru', hu'⟩ := Write.read_not_below_tuD hw hru hW₀
  refine ⟨u', hru', ?_⟩
  rcases hu' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact hact
  · rcases hact with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
    · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hwZ hZ
      exact .inl ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hwZ hZ
      exact .inr ⟨_, _, _, _, _, _, rfl⟩

/-- Every position in the content of an activated node is in activated content, after a write in
    that content. -/
theorem Value.InArlArbContent.of_actWrite_m224B {root root' x u : Value} {Q P : PathElems}
    (hru : Read root Q u) (hact : u.IsActNode_m224B) (hw : Write root (Q ++ .loan :: P) x root')
    (R : PathElems) : root'.InArlArbContent (Q ++ .loan :: R) := by
  obtain ⟨u', hru', hu'⟩ := hact.read_write hru hw
  exact ⟨Q, R, u', rfl, hru', hu'⟩

/-- An activated node read at `Q` is no mutable borrow. -/
theorem Value.IsActNode_m224B.not_mutBorrow {root u : Value} {Q : PathElems} (hru : Read root Q u)
    (hact : u.IsActNode_m224B) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hm : Read root Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) : False := by
  obtain rfl := Read.det hru hm
  rcases hact with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, he⟩
  · cases he
  · cases he

/-- **`loans_landed` (stored clause) across a write inside the content of an activated node**
    (round m224B, WRAP-V): every subject at or below the written node is in activated content
    (`Value.InArlArbContent.of_actWrite_m224B`), whatever the written node; the others are the old
    binding's, landed as before (`Value.LandedAt.writeNH_m13`). -/
theorem Env.LoansLandedOuter.updateInAct_m224B {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root new x old u : Value} {Q P : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hru : Read root Q u) (hact : u.IsActNode_m224B)
    (hrd : Read root (Q ++ .loan :: P) old) (hwr : Write root (Q ++ .loan :: P) x new)
    (hxH : ¬ x.HoldsLiveRes)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r P' α₀ hb hlP hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := hc.imp (hH α₀).mp id
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hQP : (Q ++ .loan :: P) <+: P'
    · obtain ⟨T, rfl⟩ := hQP
      refine .inr (.inr (.inl ?_))
      have h' := Value.InArlArbContent.of_actWrite_m224B hru hact hwr (P ++ T)
      simpa only [List.append_assoc, List.cons_append] using h'
    · have hl₀ : root.LandSubjectAt P' α₀ :=
        Value.LandSubjectAt.write_tuD hlP (Write.reverse_tuD hwr hrd) hQP
      exact ((h j x' root P' α₀ hget hl₀ hle₀ hc₀).writeNH_m13 hwr hrd hQP hxH).of_chain_kst
        (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P' α₀ hb hlP hle₀ hc₀).of_chain_kst (hC α₀)

/-- **`promise_landed` (stored clause) across a write inside the content of an activated node**
    (round m224B, WRAP-V): a borrow at or below the activated node's content is not exposed; for
    a borrow above the activated node, a subject at or below the written node is in activated
    content within the borrow's content, any other is the old content's
    (`Value.PromiseLanded.writeContentNH_m13`); a borrow off the path is the old one. -/
theorem Env.PromiseLandedOuter.updateInAct_m224B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root new x old u : Value} {Q P : PathElems} (h : Env.PromiseLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hru : Read root Q u) (hact : u.IsActNode_m224B)
    (hr : Read root (Q ++ .loan :: P) old) (hw : Write root (Q ++ .loan :: P) x new)
    (hxH : ¬ x.HoldsLiveRes)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedOuter D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle hsub hexp hlX ha
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, h'⟩
    · exact .inl (.inl ((hH _).mp hh₀))
    · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
    · exact .inr ⟨hcur ▸ hj, h'⟩
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have ha₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := ha.imp (hH _).mp id
  by_cases hji : j ≠ i
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle₀ hsub₀ hexp hlX ha₀).of_chain (hC a)
  obtain rfl : j = i := Classical.byContradiction hji
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  subst hb'
  obtain ⟨u', hru', hu'⟩ := hact.read_write hru hw
  /- a borrow in the activated node's content is not exposed -/
  have hnotin : ∀ R, S ≠ Q ++ .loan :: R := fun R hSR =>
    hexp.2.2 (hSR ▸ Value.InArlArbContent.of_actWrite_m224B hru hact hw R)
  have hneQ : S ≠ Q := fun hSQ => hu'.not_mutBorrow hru' (hSQ ▸ hrS)
  by_cases hQS : (Q ++ .loan :: P) <+: S
  · exfalso
    obtain ⟨S', rfl⟩ := hQS
    exact hnotin (P ++ S') (by simp only [List.append_assoc, List.cons_append])
  by_cases hSW : S <+: (Q ++ .loan :: P)
  · rcases List.prefix_or_prefix_of_prefix hSW (List.prefix_append Q (.loan :: P)) with
      hSQ | hQS'
    · obtain ⟨Y, rfl⟩ := hSQ
      cases Y with
      | nil => exact absurd (List.append_nil S).symm hneQ
      | cons e Q' =>
      have hw' : Write root (S ++ e :: (Q' ++ .loan :: P)) x new := by
        simpa only [List.append_assoc, List.cons_append] using hw
      have hr' : Read root (S ++ e :: (Q' ++ .loan :: P)) old := by
        simpa only [List.append_assoc, List.cons_append] using hr
      obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split hw'
      obtain rfl := Read.det hw₂.readback hrS
      obtain ⟨w₀, rfl, hwZ, rfl⟩ := Write.cons_inv_mutBorrow hw₁
      obtain ⟨n₂, hn₂, hrold⟩ := Read.split hr'
      obtain rfl := Read.det hn₂ hr₁
      obtain ⟨c, hc, hrold'⟩ := Read.cons_iff.mp hrold
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have hruw : Read w₀ Q' u := by
        obtain ⟨n₃, hn₃, hru₃⟩ := Read.split hru
        obtain rfl := Read.det hn₃ hr₁
        obtain ⟨c₃, hc₃, hrc₃⟩ := Read.cons_iff.mp hru₃
        simp only [Value.childAt, Option.some.injEq] at hc₃
        subst hc₃
        exact hrc₃
      have hSlt : ∀ e Y, S ≠ (S ++ .deref :: (Q' ++ .loan :: P)) ++ e :: Y := fun e Y he => by
        have := congrArg List.length he
        simp at this
      have hQS'' : ¬ (S ++ .deref :: (Q' ++ .loan :: P)) <+: S := fun hp => by
        have := hp.length_le
        simp only [List.length_append, List.length_cons] at this
        omega
      have hexp₀ : root.ExposedMB D S :=
        ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw' hr') hSlt,
          fun hbb => hexp.2.1 (hbb.write_tuD hw' hQS'' fun hx => absurd hx hxH),
          fun harl => hexp.2.2 (harl.write_tuD hw' hQS'')⟩
      by_cases hZX : (Q' ++ .loan :: P) <+: X
      · obtain ⟨T, rfl⟩ := hZX
        refine .inr (.inr (.inr (.inl ?_)))
        have h' := Value.InArlArbContent.of_actWrite_m224B hruw hact hwZ (P ++ T)
        simpa only [List.append_assoc, List.cons_append] using h'
      · have hl₀ : w₀.LandSubjectAt X a :=
          Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX
        have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hr₁ hle₀ hsub₀ hexp₀ hl₀ ha₀
        refine (hp.writeContentNH_m13 hwZ hrold' hZX hxH fun hfc => hfc.write_tuD hw' ?_).of_chain
          (hC a)
        intro hp'
        exact hZX (List.cons_prefix_cons.mp ((List.prefix_append_right_inj S).mp hp')).2
    · exfalso
      obtain ⟨Y, rfl⟩ := hQS'
      cases Y with
      | nil => exact hneQ (List.append_nil Q)
      | cons e R =>
          obtain ⟨T, hT⟩ := hSW
          simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
            List.cons.injEq] at hT
          obtain ⟨rfl, -⟩ := hT
          exact hnotin R rfl
  · have hoff : ∀ Y, ¬ (Q ++ .loan :: P) <+: S ++ Y := fun Y hp => by
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append S Y) with h' | h'
      · exact hQS h'
      · exact hSW h'
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) hrS hQS
    rcases hn' with rfl | ⟨Z, he, -, -⟩
    swap
    · exact absurd ⟨Z, he.symm⟩ hSW
    have hexp₀ : root.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr)
          fun e Y he => hQS ⟨e :: Y, he.symm⟩,
        fun hbb => hexp.2.1 (hbb.write_tuD hw hQS fun hx => absurd hx hxH),
        fun harl => hexp.2.2 (harl.write_tuD hw hQS)⟩
    have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w X a hget hrn' hle₀ hsub₀ hexp₀ hlX ha₀
    refine (?_ : Value.PromiseLanded D Ω new S w τ_p X a).of_chain (hC a)
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr (hp.write_tuD hw (hoff _)))))

/-! ## RAISE: a header rewrite of a folded value under the anchor-local clause -/

/-- Proof-only (round m224B): **the anchor-local "no landing walk is lost" of a header raise**
    `(αs₁, τs₁) ↦ (αs'₁, τs'₁)` of the folded value `T₁ n₁ … vs₁ ηs₁`: a landing walk to a `⊥` from
    the field `j` of the raised fold at its declared type under the OLD header is, on a prefix, a
    landing walk to a `⊥` from the same field at its declared type under the NEW header. (Clause 4
    of `Env.RaiseCert_m174C` since round m224B; it implies the former clause 4,
    `Value.BelowBotD.write_raise_m224B`, and is what the promise clause reads inside a borrow's
    content, where a walk from an anchor above the borrow does not serve.) -/
def Value.RaiseLocal_m224B (D : BC.DeclCtx) (T₁ : String) (n₁ : Nat)
    (αs₁ αs'₁ : List (Option Lifetime)) (τs₁ τs'₁ : List BC.Ty) (vs₁ : List Value)
    (ηs₁ : List Lifetime) : Prop :=
  ∀ (T_d : BC.TypeDecl) (j : Nat) (v : Value) (τ : BC.Ty) (S₁ : PathElems) (A : BC.Ty),
    D.HasTypeDecl T₁ T_d → vs₁[j]? = some v →
    (T_d.fieldTypesExists n₁ αs₁ τs₁ (ηs₁.map some))[j]? = some τ →
    Value.StructAtD D true v τ S₁ (.bot A) →
    ∃ (τ' : BC.Ty) (S₁a S₁b : PathElems) (A' : BC.Ty), S₁ = S₁a ++ S₁b ∧
      (T_d.fieldTypesExists n₁ αs'₁ τs'₁ (ηs₁.map some))[j]? = some τ' ∧
      Value.StructAtD D true v τ' S₁a (.bot A')

/-- A folded value with its header and type arguments changed has the same walk head (both ways
    by symmetry). -/
theorem Value.walkHeadEq_adtHdr_m224B {T : String} {k : Nat} {h h' : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} :
    Value.WalkHeadEqTuD (.adt T k false h τs vs ηs ζ φ) (.adt T k false h' τs' vs ηs ζ φ) :=
  ⟨PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl,
    fun e he => by
      cases e with
      | field j => simpa [Value.FoldedSpineAlong] using he
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at he,
    (fun _ _ _ _ _ he => by cases he), (fun _ he => by cases he),
    (fun _ _ _ _ _ _ he => by cases he), (fun _ he => by cases he),
    (fun _ _ _ _ _ _ _ _ _ he => by cases he; exact ⟨_, _, _, _, rfl⟩), (fun h => h),
    (fun _ _ _ _ _ _ _ _ _ _ he => by cases he), (fun h => h), (fun _ _ _ _ _ he => by cases he)⟩

/-- An ADT value is no landing subject's node: no hard loan. -/
theorem Value.adt_not_hardLoanAt_m224B {T : String} {k : Nat} {c : Bool} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (a : Lifetime) : ¬ (Value.adt T k c h τs vs ηs ζ φ).HardLoanAt [] a := by
  rintro ((⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) | ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩)
  · cases Read.det hr (.base rfl rfl)
  · cases Read.det hr (.base rfl rfl)
  · cases Read.det hr (.base rfl rfl)

/-- **Activated contents are kept by a header rewrite of a folded value** (round m177B; moved here
    from `Reorg/FoldPassRaise.lean` in round m224B, unchanged): the rewritten node keeps its
    children and is neither an activated reserved borrow nor loan (the `Value.InArlArbContent`
    half of `Value.InArlArbContent.write_skel_tuD`, which does not read the fold's header). -/
theorem Value.InArlArbContent.write_adtRaise_m177B {root root' : Value} {W P : PathElems}
    {T : String} {n : Nat} {hd hd' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : root.InArlArbContent P) (hw : Write root W (.adt T n false hd' τs' vs ηs ζ φ) root')
    (hr : Read root W (.adt T n false hd τs vs ηs ζ φ)) : root'.InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  obtain ⟨u', hru', hu'⟩ := Write.read_same_tuD hw hr
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hru
  refine ⟨Q₀, R, u', rfl, hru', ?_⟩
  rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · rcases hu' with ⟨-, he, -⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · cases he
    · exact .inl ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨c', he⟩ := Write.arb_fwd_tuD hwZ hZ
      exact .inl ⟨_, _, _, _, _, he⟩
  · rcases hu' with ⟨-, he, -⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · cases he
    · exact .inr ⟨_, _, _, _, _, _, rfl⟩
    · obtain ⟨c', he⟩ := Write.arl_fwd_tuD hwZ hZ
      exact .inr ⟨_, _, _, _, _, _, he⟩

/-- **A typing anchor's landing walk across a header raise** (round m224B): a landing walk to a
    `⊥` from a typing anchor of `root` is, on a prefix, a landing walk to a `⊥` from a typing
    anchor of `root'` at the same position. An anchor at a field of the raised fold reads the new
    header (`Value.RaiseLocal_m224B`); every other anchor keeps its type, and its walk passes the
    raised node, whose walk head is unchanged (the walk reads the fold's field types off the
    TYPE, not off the node's header). -/
theorem Value.TypeAnchor.write_raise_m224B {root root' v : Value} {W Q : PathElems} {τ : BC.Ty}
    {T₁ : String} {n₁ : Nat} {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty}
    {τs₁ τs'₁ : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool}
    (h : root.TypeAnchor D Q v τ)
    (hw : Write root W (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) root')
    (hr : Read root W (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hloc : Value.RaiseLocal_m224B D T₁ n₁ αs₁ αs'₁ τs₁ τs'₁ vs₁ ηs₁)
    {P : PathElems} {A : BC.Ty} (hst : Value.StructAtD D true v τ P (.bot A)) :
    ∃ (v' : Value) (τ' : BC.Ty) (P₁ P₂ : PathElems) (A' : BC.Ty), P = P₁ ++ P₂ ∧
      root'.TypeAnchor D Q v' τ' ∧ Value.StructAtD D true v' τ' P₁ (.bot A') := by
  have hH : Value.WalkHeadEqTuD (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) := Value.walkHeadEq_adtHdr_m224B
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  have hsp' := Value.FoldedSpineAlong.write_same_tuD hsp hw hr hH
  obtain ⟨v', hrQ', hv'⟩ := Write.read_same_tuD hw hr hH.1 hrQ
  have hwalk : Value.StructAtD D true v' τ P (.bot A) := by
    rcases hv' with ⟨rfl, rfl, rfl⟩ | rfl | ⟨Z, rfl, -, hwZ⟩
    · exact hst.of_headEq_tuD hH
    · exact hst
    · obtain ⟨m, hrm, hrest⟩ := Read.split hr
      obtain rfl := Read.det hrm hrQ
      exact hst.write_same_tuD hwZ hrest hH
  rcases hcase with ⟨k, T, m, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, hτe⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, hτe⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrK
    rcases hn' with ⟨hWQ, hne, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · /- the anchor is a field of the raised fold: the anchor-local clause -/
      subst hWQ
      cases hne
      have hv'v : v' = v := by
        rcases hv' with ⟨hWW, -, -⟩ | rfl | ⟨Z, hWZ, -, -⟩
        · have := congrArg List.length hWW
          simp at this
        · rfl
        · have := congrArg List.length hWZ
          simp at this
      subst hv'v
      have hvk : vs₁[k]? = some v' := by
        obtain ⟨d, hd, hdx⟩ := Read.split hrQ
        obtain rfl := Read.det hd hr
        obtain ⟨c₂, hc₂, hrc₂⟩ := Read.cons_iff.mp hdx
        obtain rfl := Read.det hrc₂ (.base rfl rfl)
        simpa [Value.childAt] using hc₂
      obtain ⟨τ', S₁a, S₁b, A', rfl, hτ', hst'⟩ := hloc T_d k v' τ P A hT hvk hτ hst
      exact ⟨v', τ', S₁a, S₁b, A', rfl, ⟨W, hsp', hrQ', .inl ⟨k, T₁, n₁, αs'₁, θ₁, τs'₁, vs₁, ηs₁,
        none, φ₁, T_d, rfl, hrn', hT, hτ'⟩⟩, hst'⟩
    · exact ⟨v', τ, P, [], A, by simp, ⟨Q₀, hsp', hrQ', .inl ⟨k, T, m, αs, θ₀, τs, vs, ηs, ζ,
        φ, T_d, rfl, hrn', hT, hτ⟩⟩, hwalk⟩
    · obtain ⟨vs', rfl⟩ := Write.adt_fwd_tuD hwZ hZ
      exact ⟨v', τ, P, [], A, by simp, ⟨Q₀, hsp', hrQ', .inl ⟨k, T, m, αs, θ₀, τs, vs', ηs, ζ,
        φ, T_d, rfl, hrn', hT, hτ⟩⟩, hwalk⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrB
    obtain ⟨c', rfl⟩ : ∃ c', n' = .activatedResBorrow α τ_p β τ_f c' := by
      rcases hn' with ⟨-, he, -⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · cases he
      · exact ⟨c, rfl⟩
      · exact Write.arb_fwd_tuD hwZ hZ
    exact ⟨v', τ, P, [], A, by simp, ⟨Q₀, hsp', hrQ', .inr (.inl ⟨α, τ_p, β, τ_f, c', rfl, hrn',
      hτe⟩)⟩, hwalk⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrL
    obtain ⟨c₁, rfl⟩ : ∃ c₁, n' = .activatedResLoan α τ_p τ_c β τ_f c₁ := by
      rcases hn' with ⟨-, he, -⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · cases he
      · exact ⟨c, rfl⟩
      · exact Write.arl_fwd_tuD hwZ hZ
    have hrc : Read root (Q₀ ++ [.loan]) c := hrL.append (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩)
    obtain ⟨c₂, hrc₂, hc₂⟩ := Write.read_same_tuD hw hr hH.1 hrc
    have hrc₁ : Read root' (Q₀ ++ [.loan]) c₁ :=
      hrn'.append (Read.cons_iff.mpr ⟨c₁, rfl, .base rfl rfl⟩)
    obtain rfl := Read.det hrc₂ hrc₁
    refine ⟨v', τ, P, [], A, by simp, ⟨Q₀, hsp', hrQ', .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c₂, rfl,
      hrn', ?_, ?_, hτe⟩)⟩, hwalk⟩
    · rcases hc₂ with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · exact hH.2.1 _ hcs
      · exact hcs
      · cases Z with
        | nil => exact absurd rfl hZ
        | cons e₁ Z => exact (Write.foldedSpineAlong_single hwZ .loan).mpr hcs
    · rcases hc₂ with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, hWZ, -, hwZ⟩
      · exact fun h => hres (hH.2.2.2.2.2.2.2.2.2.1 h)
      · exact hres
      · refine fun h => hres (Write.holdsLiveRes_back hwZ (fun hx m hm => ?_) h)
        obtain rfl := Read.det (hWZ ▸ hr) (hrc.append hm)
        exact hH.2.2.2.2.2.2.2.2.2.1 hx

/-- **Deep below `⊥` is kept by a header raise under the anchor-local clause** (round m224B; the
    former clause 4 of `Env.RaiseCert_m174C`, now a consequence of the new one). -/
theorem Value.BelowBotD.write_raise_m224B {root root' : Value} {W S : PathElems}
    {T₁ : String} {n₁ : Nat} {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty}
    {τs₁ τs'₁ : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool}
    (h : root.BelowBotD D S)
    (hw : Write root W (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) root')
    (hr : Read root W (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hloc : Value.RaiseLocal_m224B D T₁ n₁ αs₁ αs'₁ τs₁ τs'₁ vs₁ ηs₁) : root'.BelowBotD D S := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  obtain ⟨v', τ', P₁, P₂, A', rfl, hanc', hst'⟩ := hanc.write_raise_m224B hw hr hloc hst
  exact ⟨Q, v', τ', P₁, P₂ ++ S₂, A', by simp only [List.append_assoc], hanc', hst'⟩

/-- **A header raise under the anchor-local clause carries deep `⊥` and activated content
    forward** (round m224B). -/
theorem Value.HeadFwd_m224B.raise {T₁ : String} {n₁ : Nat} {αs₁ αs'₁ : List (Option Lifetime)}
    {θ₁ : BC.Ty} {τs₁ τs'₁ : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool}
    (hloc : Value.RaiseLocal_m224B D T₁ n₁ αs₁ αs'₁ τs₁ τs'₁ vs₁ ηs₁) :
    Value.HeadFwd_m224B D (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) :=
  fun _ _ _ _ hw hr => ⟨fun h => h.write_raise_m224B hw hr hloc,
    fun h => h.write_adtRaise_m177B hw hr⟩

end BorrowCheck.LLBCA

end
