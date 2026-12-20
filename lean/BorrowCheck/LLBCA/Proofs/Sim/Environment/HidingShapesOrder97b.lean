module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesFold87b

@[expose] public section

/-! # The carried state across a header retarget (round m97D, U3)

`reports/bc3-wD-m97.md`, plan U3 of `reports/bc3-wC-m92.md` (statement S3). Round m87D's residue
`Env.RetargetNext_m87D` asked for a step at the retargeted state from the old state's
`¬ LandedAt` (not transportable; the subject may be realized there). Its replacement carries the
descent state instead (`Env.retargetCarry_m93`): after the header retarget of a nested fold `N`
on the subject's path (`Env.descTAJ_m97D`, which records the write into the root), the subject's
path still lies on the root's folded spine out of activated content, and a promise-descent state
(round m89A's `Env.DescStateC_m89A false false`: no `⊥` closure) exists at the root of a field of
the retargeted fold, or at a deeper innermost drop inside that field, with a **strictly shorter
rest of the path**. Nothing is read off the goal at the retargeted state.

The core is round m92C's `SpineTo_m62D.retargetCarry_m92C` (the new header's field type does not
reflect the subject; the field's view reflects it, or there is an innermost drop inside it); the
rest is bookkeeping: the two spine facts across a write of a node with the same children
(`Value.FoldedSpineAlong.sameChildren_m97D`, `Value.InArlArbContent.back_sameChildren_m97D`), the
walk context (`Env.RealRel_m68D.hctx_m97D`: `Γ^Ω` only reads the hidden lifetimes and the
anchors) and a seed of the promise descent at a given fold site (`Env.descSeedAtC_m97D`). Round
m104D: `Env.retargetCarry_m93` is generic in the kind `b` of the state (a retarget inside reserved
content carries a kind-`(false, false)` state at a fold site inside the content). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Bookkeeping -/

/-- `Γ^Ω` is kept by a REAL step (it only reads the hidden lifetimes and the anchors). -/
theorem Env.RealRel_m68D.hctx_m97D {Γ : BC.LftCtx} {Ω Ω₁ : Env} (h : Env.RealRel_m68D Ω Ω₁) :
    Env.hctx Γ Ω₁ = Env.hctx Γ Ω :=
  Env.hctx_congr (fun x => by rw [h.2.1]) (fun p => by rw [h.2.2.1]) h.2.2.2.2

/-- A write strictly below an activated reserved loan keeps its head. -/
theorem Write.arl_back_m97D {old x n : Value} {W : PathElems} (hw : Write old W x n)
    (hW : W ≠ []) {α : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {c : Value} (hn : n = .activatedResLoan α τ_p τ_c β τ_f c) :
    ∃ c₀, old = .activatedResLoan α τ_p τ_c β τ_f c₀ := by
  cases hw with
  | base hp _ => exact absurd hp hW
  | activatedResLoan hv _ ho _ =>
      subst hv
      rw [ho] at hn
      simp only [Value.activatedResLoan.injEq] at hn
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hn
      exact ⟨_, rfl⟩
  | var _ _ ho _ | derefBox _ _ ho _ | derefMutBorrow _ _ ho _ | cyclicMutBorrow _ _ ho _
  | pinnedMutBorrow _ _ ho _ | deadMutBorrow _ _ ho _ | deadShrBorrow _ _ ho _
  | virtualMutLoan _ _ ho _ | fakeMutLoan _ _ ho _ | bot _ _ ho _ | shrLoan _ _ ho _
  | activatedResBorrow _ _ ho _ | resLoan _ _ ho _
  | cyclicResLoan _ _ ho _ | fieldTuple _ _ _ ho _ | fieldAdt _ _ _ ho _ | fieldVariants _ _ _ ho _
  | ifThenElse _ _ ho _ =>
      rw [ho] at hn
      cases hn

/-- A write strictly below an activated reserved borrow keeps its head. -/
theorem Write.arb_back_m97D {old x n : Value} {W : PathElems} (hw : Write old W x n)
    (hW : W ≠ []) {α : Option Lifetime} {τ_p : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {c : Value} (hn : n = .activatedResBorrow α τ_p β τ_f c) :
    ∃ c₀, old = .activatedResBorrow α τ_p β τ_f c₀ := by
  cases hw with
  | base hp _ => exact absurd hp hW
  | activatedResBorrow hv _ ho _ =>
      subst hv
      rw [ho] at hn
      simp only [Value.activatedResBorrow.injEq] at hn
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hn
      exact ⟨_, rfl⟩
  | var _ _ ho _ | derefBox _ _ ho _ | derefMutBorrow _ _ ho _ | cyclicMutBorrow _ _ ho _
  | pinnedMutBorrow _ _ ho _ | deadMutBorrow _ _ ho _ | deadShrBorrow _ _ ho _
  | virtualMutLoan _ _ ho _ | fakeMutLoan _ _ ho _ | bot _ _ ho _ | shrLoan _ _ ho _
  | activatedResLoan _ _ ho _ | resLoan _ _ ho _
  | cyclicResLoan _ _ ho _ | fieldTuple _ _ _ ho _ | fieldAdt _ _ _ ho _ | fieldVariants _ _ _ ho _
  | ifThenElse _ _ ho _ =>
      rw [ho] at hn
      cases hn

/-- **Activated contents pull back across a write of a node with the same children** (the new
    node itself being no activated reservation). -/
theorem Value.InArlArbContent.back_sameChildren_m97D {v v' x n : Value} {W P : PathElems}
    (hw : Write v W x v') (hr : Read v W n) (hc : ∀ e, x.childAt e = n.childAt e)
    (hx : (∀ α τ_p β τ_f c, x ≠ .activatedResBorrow α τ_p β τ_f c) ∧
      ∀ α τ_p τ_c β τ_f c, x ≠ .activatedResLoan α τ_p τ_c β τ_f c)
    (h : v'.InArlArbContent P) : v.InArlArbContent P := by
  obtain ⟨Q₀, R, u, hP, hru, hu⟩ := h
  rcases Write.read_cases hw hru with ⟨-, hr'⟩ | ⟨S, rfl, hxS⟩ | ⟨S, -, hS, old, hro, hwo⟩
  · exact ⟨Q₀, R, u, hP, hr', hu⟩
  · cases S with
    | nil =>
        obtain rfl := Read.det hxS (.base rfl rfl)
        exfalso
        rcases hu with ⟨α, τ_p, β, τ_f, c, he⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, he⟩
        · exact hx.1 α τ_p β τ_f c he
        · exact hx.2 α τ_p τ_c β τ_f c he
    | cons e S =>
        obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp hxS
        rw [hc e] at hce
        exact ⟨W ++ e :: S, R, u, hP, hr.append (Read.cons_iff.mpr ⟨c, hce, hcr⟩), hu⟩
  · rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
    · obtain ⟨c₀, rfl⟩ := Write.arb_back_m97D hwo hS rfl
      exact ⟨Q₀, R, _, hP, hro, .inl ⟨α, τ_p, β, τ_f, c₀, rfl⟩⟩
    · obtain ⟨c₀, rfl⟩ := Write.arl_back_m97D hwo hS rfl
      exact ⟨Q₀, R, _, hP, hro, .inr ⟨α, τ_p, τ_c, β, τ_f, c₀, rfl⟩⟩

/-- **Folded spines through a rewritten node are kept** when the new node has the old one's
    spines. -/
theorem Value.FoldedSpineAlong.sameChildren_m97D {v v' x n : Value} {W S : PathElems}
    (hw : Write v W x v') (hr : Read v W n)
    (hs : ∀ Y, n.FoldedSpineAlong Y → x.FoldedSpineAlong Y)
    (h : v.FoldedSpineAlong (W ++ S)) : v'.FoldedSpineAlong (W ++ S) := by
  obtain ⟨hW, hn⟩ := (Value.FoldedSpineAlong.append_iff_tuD hr).mp h
  refine (Value.FoldedSpineAlong.append_iff_tuD hw.readback).mpr ⟨?_, hs S hn⟩
  exact Value.FoldedSpineAlong.write_tuD hW hw (fun e Y he => by simp at he)

/-- Two folded nodes with the same fields have the same folded spines. -/
theorem Value.adtFoldedSpine_m97D {T : String} {n : Nat} {c c' : Bool} {hd hd' : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime}
    {φ φ' : Bool} :
    ∀ (Y : PathElems), (Value.adt T n c hd τs vs ηs ζ φ).FoldedSpineAlong Y →
      (Value.adt T n c' hd' τs' vs ηs' ζ' φ').FoldedSpineAlong Y
  | [], _ => trivial
  | e :: _, h => by
      cases e with
      | field _ | var | deref | loan | cycle | bot | ifThenElse => exact h

/-- Two ADT nodes with the same fields have the same children. -/
theorem Value.adtChildAt_m97D {T : String} {n : Nat} {c c' : Bool} {hd hd' : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime}
    {φ φ' : Bool} (e : PathElem) :
    (Value.adt T n c' hd' τs' vs ηs' ζ' φ').childAt e = (Value.adt T n c hd τs vs ηs ζ φ).childAt e := by
  cases e with
  | field _ | var | deref | loan | cycle | bot | ifThenElse => rfl

/-- **The seed of the promise descent at a given fold site** (round m82A's
    `Env.descSeedAt_m82A` without the `⊥` closure, hence without `¬ LandedAt`; round m89A's
    `Env.descSeedC_m89A` with the fold site's spine exposed). -/
theorem Env.descSeedAtC_m97D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (hsp : root.FoldedSpineAlong P) {Q₀ : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {R' : PathElems} {π' : List HStep_m61D} {T_d₀ : BC.TypeDecl}
    (hk'₀ : k < (T_d₀.fieldTypesExists n αs τs (ηs.map some)).length) {Γk : BC.LftCtx}
    (hR : P = Q₀ ++ .field k :: R')
    (hr : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hsp' : SpineTo_m62D vs[k] R' π' u) (hT₀ : D.HasTypeDecl T T_d₀)
    (hΓ : BC.Ctx.Le (Env.hctx Γ Ω) Γk)
    (hse : Sees_m61D D Γk vs[k].toBC π' (some a))
    (hns : ¬ Sees_m61D D Γk (T_d₀.fieldTypesExists n αs τs (ηs.map some))[k] π' (some a)) :
    ∃ F : Env.FoldSite_m73D D Ω i, F.root = root ∧ F.Q₀ = Q₀ ∧ F.k = k ∧
      Env.DescStateC_m89A false false D Δ Γ Ω i F P a u [] [] F.fld R' π' F.τk (F.ΑD Δ Γ) Γk := by
  have hwf := hs.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hQ : root.FoldedSpineAlong Q₀ := Value.FoldedSpineAlong.prefix_m73D (hR ▸ hsp)
  have hwfK := Value.WellFormed.read_at_spine hr (hwf.bindingsWf _ hmem) hQ
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  cases hT₀.unique hT
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  /- round m490B: the seed is the chosen provider's typing, at `∅` when R10.3 holds -/
  have hsubBC : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Env.foldIdx_m490B D Δ Γ Ω root Q₀)
      vs[k].toBC (T_d₀.fieldTypesExists n αs τs (ηs.map some))[k] :=
    Env.foldTyping_idx_m490B hs i x root Q₀ T n αs θ₀ τs vs ηs φ T_d₀ hb hQ hr hT₀ k hk hk'₀
  obtain ⟨hτw, hτv⟩ := Env.fieldNode_wf_valid_m69D hwf hb hQ hr hT hk'₀ .nil
  refine ⟨⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, T_d₀, hi, hb, hQ, hr, hk, hT, hk'₀⟩,
    rfl, rfl, rfl, .nil, .base rfl rfl, by simp [hR], hsp', hsubBC.toTransFree hD hfwf,
    fun w σ' hrep hw => ?_, hτw, hτv, hΓ, hse, hns, trivial⟩
  rw [hrep.nil_inv_m73D]
  exact hw

/-! ## The carried state -/

/-- Round m392B: `Env.retargetCarry_m93` with the subject's path out of activated content only under the guard `κ` (transported). -/
theorem Env.retargetCarryK_m392B {b c : Bool} {κ : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {n₂ : Nat} {αs₂ αs' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π
      (.adt T₂ (αs'.map BC.LftVar.ofOpt) τs') Αn Γw)
    (hun : u.LandNode_m62D a) (hspP : F.root.FoldedSpineAlong P)
    (harl : κ → ¬ F.root.InArlArbContent P)
    (hs₁ : Env.RealState_m68D D Δ Γ Ω₁) (hrel : Env.RealRel_m68D Ω Ω₁)
    (hcur₁ : i < Ω₁.curFrame.bindings.length) {root' : Value}
    (hget₁ : Ω₁.bindings[i]? = some (.named F.x, root'))
    (hw : Write F.root (F.Q₀ ++ .field F.k :: R)
      (.adt T₂ n₂ false (some (αs', θ₂)) τs' ws ηs₂ none φ₂) root') :
    root'.FoldedSpineAlong P ∧ (κ → ¬ root'.InArlArbContent P) ∧
      ∃ (F' : Env.FoldSite_m73D D Ω₁ i) (Rf' : PathElems) (π' : List HStep_m61D)
        (Γk : BC.LftCtx), F'.root = root' ∧ P = F'.Q₀ ++ .field F'.k :: Rf' ∧
        Rf'.length < Rrest.length ∧
        Env.DescStateC_m89A false false D Δ Γ Ω₁ i F' P a u [] [] F'.fld Rf' π' F'.τk
          (F'.ΑD Δ Γ) Γk := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨-, hrW, -⟩ := hst.rootRead_m81D
  obtain ⟨-, -, hP, hsp, -, -, -, -, hle, -, hns, -⟩ := hst
  have hPW : P = (F.Q₀ ++ .field F.k :: R) ++ Rrest := by
    rw [hP]
    simp
  have hrW' := hw.readback
  /- the two spine facts at the new root -/
  have hsp' : root'.FoldedSpineAlong P := by
    rw [hPW] at hspP ⊢
    exact Value.FoldedSpineAlong.sameChildren_m97D hw hrW Value.adtFoldedSpine_m97D hspP
  have harl' : κ → ¬ root'.InArlArbContent P := fun hκ h =>
    harl hκ (Value.InArlArbContent.back_sameChildren_m97D hw hrW Value.adtChildAt_m97D
      ⟨(fun _ _ _ _ _ he => by cases he), (fun _ _ _ _ _ _ he => by cases he)⟩ h)
  refine ⟨hsp', harl', ?_⟩
  /- the retargeted node at `Ω₁`: well formed, fields with hidden anchors -/
  have hmem₁ : (BC.Binder.named F.x, root') ∈ Ω₁.bindings := List.mem_of_getElem? hget₁
  have hspW' : root'.FoldedSpineAlong (F.Q₀ ++ .field F.k :: R) :=
    ((Value.FoldedSpineAlong.append_iff_tuD hrW').mp (hPW ▸ hsp')).1
  have hwfN := Value.WellFormed.read_at_spine hrW' (hs₁.1.bindingsWf _ hmem₁) hspW'
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, -, hvs, -⟩ := hwfN
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hahR : root'.AnchorsHidden := hs₁.2.1.2.2.2 _ root' hmem₁
  have hahN : (Value.adt T₂ n₂ false (some (αs', θ₂)) τs' ws ηs₂ none φ₂).AnchorsHidden :=
    Value.AnchorsHidden.read_m82A hahR hspW'.var_bot_not_mem.2 hrW'
  have hwfw : ∀ (j : Nat) (w : Value), ws[j]? = some w →
      ∃ Α ad, w.WellFormed D Δ (Env.hctx Γ Ω₁) Α ad := by
    intro j w hj
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
    exact ⟨_, _, Values.WellFormed.get hvs j hj'⟩
  have hahw : ∀ (j : Nat) (w : Value), ws[j]? = some w → w.AnchorsHidden := fun j w hj =>
    Value.AnchorsHidden.child_m82A (e := .field j) hahN hj (by simp)
  have hΓ : BC.Ctx.Le (Env.hctx Γ Ω₁) Γw := by
    rw [hrel.hctx_m97D]
    exact hle
  /- round m92C's core -/
  obtain ⟨j, w, R₂, π₂, hRr, -, hwj, hspw, hnsj, hcase⟩ :=
    SpineTo_m62D.retargetCarry_m92C hD hsp hun hT hns hwfw hahw hΓ
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hwj
  have hk' : j < (T_d.fieldTypesExists n₂ αs' τs' (ηs₂.map some)).length := hlen ▸ hj
  rcases hcase with ⟨hse, -⟩ | hdrop
  · /- the field's view reflects the subject: the retargeted fold is the new fold site -/
    obtain ⟨F', hroot', hQ', hk₁, hst'⟩ := Env.descSeedAtC_m97D hs₁ hget₁ hcur₁ hsp' hj hk'
      (by rw [hPW, hRr]) hrW' hspw hT hΓ hse
      (hnsj _ (List.getElem?_eq_getElem hk'))
    refine ⟨F', R₂, π₂, Γw, hroot', ?_, by rw [hRr]; simp, hst'⟩
    rw [hQ', hk₁, hPW, hRr]
  · /- an innermost drop strictly inside the field -/
    obtain ⟨Q₁, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R'', π'', T_d', hk'', Γk, -, hR₂, hr₁,
      hsp₂, hT', hΓk, -, -, hse, hns', -, -⟩ := hdrop
    have hrK : Read root' ((F.Q₀ ++ .field F.k :: R) ++ .field j :: Q₁)
        (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) :=
      hrW'.append (.fieldAdt rfl hwj rfl hr₁)
    obtain ⟨F', hroot', hQ', hk₁, hst'⟩ := Env.descSeedAtC_m97D hs₁ hget₁ hcur₁ hsp' hk hk''
      (by rw [hPW, hRr, hR₂]; simp) hrK hsp₂ hT' hΓk hse hns'
    refine ⟨F', R'', π'', Γk, hroot', ?_, ?_, hst'⟩
    · rw [hQ', hk₁, hPW, hRr, hR₂]
      simp
    · rw [hRr, hR₂]
      simp only [List.length_cons, List.length_append]
      omega

/-- **S3 — the carried state across a header retarget** (proved, round m97D; the statement
    `Env.retargetCarry_m93` of `reports/bc3-wC-m92.md`). At a descent state (with or without the
    `⊥` closure) whose node is a nested fold `N = T₂⟨αs₂, τs₂⟩{ws}` related to its target
    `T₂⟨αs', τs'⟩`, let `Ω₁` be any state related to `Ω` in which the binding's root is `F.root`
    with `N` rewritten into `T₂⟨αs', τs'⟩{ws}` (the header retarget, `Env.descTAJ_m97D`). Then in
    `Ω₁` the subject's path lies on the new root's folded spine, out of activated content, and a
    promise-descent state (no `⊥` closure) starts at a fold site of `Ω₁` on the subject's path —
    the retargeted fold itself (its field `j`, when the field's view reflects the subject) or an
    innermost fold drop strictly inside that field — **with a strictly shorter rest of the path**.
    No landing fact at `Ω₁` is used or produced. -/
theorem Env.retargetCarry_m93 {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {n₂ : Nat} {αs₂ αs' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π
      (.adt T₂ (αs'.map BC.LftVar.ofOpt) τs') Αn Γw)
    (hun : u.LandNode_m62D a) (hspP : F.root.FoldedSpineAlong P)
    (harl : ¬ F.root.InArlArbContent P)
    (hs₁ : Env.RealState_m68D D Δ Γ Ω₁) (hrel : Env.RealRel_m68D Ω Ω₁)
    (hcur₁ : i < Ω₁.curFrame.bindings.length) {root' : Value}
    (hget₁ : Ω₁.bindings[i]? = some (.named F.x, root'))
    (hw : Write F.root (F.Q₀ ++ .field F.k :: R)
      (.adt T₂ n₂ false (some (αs', θ₂)) τs' ws ηs₂ none φ₂) root') :
    root'.FoldedSpineAlong P ∧ ¬ root'.InArlArbContent P ∧
      ∃ (F' : Env.FoldSite_m73D D Ω₁ i) (Rf' : PathElems) (π' : List HStep_m61D)
        (Γk : BC.LftCtx), F'.root = root' ∧ P = F'.Q₀ ++ .field F'.k :: Rf' ∧
        Rf'.length < Rrest.length ∧
        Env.DescStateC_m89A false false D Δ Γ Ω₁ i F' P a u [] [] F'.fld Rf' π' F'.τk
          (F'.ΑD Δ Γ) Γk := by
  obtain ⟨h1, h2, h3⟩ := Env.retargetCarryK_m392B hs F hst hun hspP (fun _ => harl) hs₁ hrel hcur₁
    hget₁ hw
  exact ⟨h1, h2 trivial, h3⟩

end BorrowCheck.LLBCA

end
