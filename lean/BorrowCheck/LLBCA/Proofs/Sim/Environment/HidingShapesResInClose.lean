module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesResInCong

@[expose] public section

/-! # The hidden phase with `congIn` proved (round m82A, task 2)

`reports/bc3-wA-m82.md`. `Env.congInOf_m82A` proves the sub-case `congIn` of round m78A's
reservation mode from the open cases of the content descent and a **deeper-drop** case (an
innermost fold drop strictly inside the content). The deeper drop is a fold site whose field is
strictly below the current one on the subject's path, so the selection can re-seed there: this
file closes the deeper-drop case by **strong induction on the rest of the subject's path below
the fold** (`Env.selectIn_m82A`). Since the rows inside reserved content (`Env.RowAtR_m82A`) are
not rows of round m72D, the goal is the REAL decrease itself (`Env.RealDec_m82A`: a composite
restricted step lowering `Env.realLt3_m72D`), and the m73 descent's open cases are discharged by
contradiction with its absence (round m76D's device). Result: **`Env.hiddenPhase_m82A'`**, the
hidden phase of REAL from `fold` (`Env.FoldOpenAll_m82A`), `act`, the content descent's open
cases, and `Env.RealStepKeeps_m76D` — `congIn` is no longer a hypothesis. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- Proof-only (round m82A): **a REAL decrease** at the state: a composite step of the restricted
    classes lowering `Env.realLt3_m72D`. -/
def Env.RealDec_m82A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ Ω', Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω' ∧ Env.realLt3_m72D Ω' Ω

/-- **Every row inside reserved content is a REAL decrease** (proved): `dr` is a `rewriteK` step
    lowering `openMbCount`, `wrap` a `wrapEC` step at an open site, `dres` a D-RES step. -/
theorem Env.RowAtR_m82A.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.RowAtR_m82A D Δ Γ Ω) : Env.RealDec_m82A D Δ Γ Ω := by
  rcases h with ⟨Ω', N, u, hfr, hxr, hanc, hkept, hmb, hlt, hF⟩ | ⟨Ω', j, π, hat, hop, hF⟩ |
    ⟨Ω', hst, hF⟩
  · exact ⟨Ω', .single (.rewriteK hfr hxr hanc hkept hmb hF), Env.realLt3_m72D.of_openMb hlt⟩
  · exact ⟨Ω', .single (.wrapEC ⟨j, π, hat⟩ hF), hat.realLt3_m72D hop⟩
  · exact ⟨Ω', .single (.dres hst hF), hst.realLt_m70D.toLt3_m72D⟩

/-- A row of round m72D is a REAL decrease. -/
theorem Env.RowAt_m73D.dec_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.RowAt_m73D D Δ Γ Ω) : Env.RealDec_m82A D Δ Γ Ω :=
  h.toM76D.step hs

/-! ## The open cases of the content descent left after round m82A -/

/-- Proof-only (round m82A): **the open cases of the descent inside reserved content** (kind
    `true`) left after round m82A: the fields `fold`, `res`, `bot` of `Env.DropOpenB_m82A true`
    (`vmlSelf` is vacuous, `Env.vmlSelfB_m82A`; `drOther` is proved, `Env.drOtherB_m82A`).
    Verdicts (`reports/bc3-wA-m82.md`): `fold` — as round m76D's `fold` (UNKNOWN); `res` — a live
    reservation nested in reserved content, TRUE-argued (round m78A's reservation mode over the
    kind-`b` API); `bot` — Subtype-Bot at a content node, TRUE-argued (forgettability at `false`
    descends along the spine: the subject's loan would be dead, or a forgetting mode reaches a
    mutable borrow, rewritten against `&∅ mut (⊥τ_p | ⊥τ_p)`, or a live reservation, D-RES). -/
structure Env.ContentOpen_m82A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) :
    Prop where
  fold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateB_m82A true D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
    Env.GoalB_m82A true D Δ Γ Ω
  res : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateB_m82A true D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.HoldsLiveRes →
    Env.GoalB_m82A true D Δ Γ Ω
  bot : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateB_m82A true D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D τ_b N.toBC → τ_b.WellFormed D Δ.toBC → Env.GoalB_m82A true D Δ Γ Ω

/-- **The open cases of the content descent from the three left** (proved: `vmlSelf` and
    `drOther` at kind `true` are round m74D's proofs made generic). -/
theorem Env.ContentOpen_m82A.toB {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} (ha : a ∈ Ω.hidden) (hla : ¬ F.root.LandedAt D Ω P a)
    (hun : u.LandNode_m62D a) (h : Env.ContentOpen_m82A D Δ Γ Ω i F P a u) :
    Env.DropOpenB_m82A true D Δ Γ Ω i F P a u :=
  ⟨h.fold, h.res, Env.vmlSelfB_m82A hs F hla hun, Env.drOtherB_m82A hs F ha hla hun,
    fun _ => h.bot⟩

/-! ## The open parts -/

/-- Proof-only (round m82A): **the open parts of the hidden phase after `congIn`**, at a state:
    * `fold` — round m76D's field `fold` (`Env.FoldOpenAll_m82A`; UNKNOWN);
    * `act` — round m78A's sub-case (i), Subtype-ReservedLoan-Activate at a non-empty filtered
      index (crate R3; TRUE-argued, hide then D-RES), with the REAL decrease as goal;
    * `content` — the open cases of the descent inside reserved content left after round m82A
      (`Env.ContentOpen_m82A`: nested folded ADT, nested live reservation, Subtype-Bot). -/
structure Env.OpenCong_m82A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  fold : Env.FoldOpenAll_m82A D Δ Γ Ω
  act : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
    a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    ∀ (R : PathElems) (R' : BC.PathElems) (Rrest : PathElems) (π : List HStep_m61D)
      (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
      (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (e : BC.Ty),
      Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
        Rrest π t Αn Γw →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC e →
      BC.Compat D v_c.toBC e →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t →
      BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn ≠ ∅ → Env.RealDec_m82A D Δ Γ Ω
  content : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    Env.ContentOpen_m82A D Δ Γ Ω i F P a u

/-! ## The seed at an innermost drop, with the fold site exposed -/

/-- **The descent's seed at an innermost drop given by its parts** (round m76D's
    `Env.descSeedIn_m76D`, with the fold site's spine `Q₀` exposed, for the measure). -/
theorem Env.descSeedAt_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (hla : ¬ root.LandedAt D Ω P a)
    (hsp : root.FoldedSpineAlong P) {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {R' : PathElems}
    {π' : List HStep_m61D} {T_d₀ : BC.TypeDecl}
    (hk'₀ : k < (T_d₀.fieldTypesExists n αs τs (ηs.map some)).length) {Γk : BC.LftCtx}
    (hR : P = Q₀ ++ .field k :: R')
    (hr : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hsp' : SpineTo_m62D vs[k] R' π' u) (hT₀ : D.HasTypeDecl T T_d₀)
    (hΓ : BC.Ctx.Le (Env.hctx Γ Ω) Γk)
    (hse : Sees_m61D D Γk vs[k].toBC π' (some a))
    (hns : ¬ Sees_m61D D Γk (T_d₀.fieldTypesExists n αs τs (ηs.map some))[k] π' (some a))
    (hnb : Value.NoDropBelow_m76D D Γk vs[k] R' u a) :
    ∃ F : Env.FoldSite_m73D D Ω i, F.root = root ∧ F.Q₀ = Q₀ ∧
      Env.DescState_m73D D Δ Γ Ω i F P a u [] [] F.fld R' π' F.τk (F.ΑD Δ Γ) Γk ∧
      Value.NoDropBelow_m76D D Γk F.fld R' u a := by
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
  have hread : Read root (Q₀ ++ [.field k]) vs[k] :=
    hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
  refine ⟨⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, T_d₀, hi, hb, hQ, hr, hk, hT, hk'₀⟩,
    rfl, rfl, ⟨.nil, .base rfl rfl, by simp [hR], hsp', hsubBC.toTransFree hD hfwf,
    fun w σ' hrep hw => ?_, hτw, hτv, hΓ, hse, hns, fun A S hst hpre => ?_⟩, hnb⟩
  · rw [hrep.nil_inv_m73D]
    exact hw
  · obtain ⟨rest, hrest⟩ := hpre
    refine hla (.inr (.inl ⟨Q₀ ++ [.field k], vs[k], _, S, rest, A, ?_, ⟨Q₀, hQ, hread,
      .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, none, φ, T_d₀, rfl, hr, hT,
        List.getElem?_eq_getElem hk'₀⟩⟩, hst⟩))
    rw [hR, ← hrest]
    simp

/-! ## The selection by induction on the rest of the path -/

/-- **The selection at a fold site's seed, by strong induction on the rest of the subject's path
    below the fold** (round m82A): every seed state of the m73 descent at a fold site of the
    binding `i` whose field has no drop below (in the seed's walk context) gives a REAL decrease,
    given the open parts `Env.OpenCong_m82A`. The m73 descent's open cases are discharged by
    contradiction with the absence of a decrease: `fold` by the field `fold`; `res` by round
    m78A's reservation mode, whose `congIn` is `Env.congInOf_m82A` (a deeper drop is re-seeded
    at its fold site, `Env.descSeedAt_m82A`, with a strictly shorter rest: the induction) and
    whose `act` is the field `act`; `vmlSelf` and `drOther` by round m74D. -/
theorem Env.selectIn_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hO : Env.OpenCong_m82A D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} {P : PathElems} {a : Lifetime} {u : Value}
    (hb : Ω.bindings[i]? = some (.named x, root))
    (ha : a ∈ Ω.hidden) (hla : ¬ root.LandedAt D Ω P a) (hun : u.LandNode_m62D a)
    (hsp : root.FoldedSpineAlong P) :
    ∀ (m : Nat) (F : Env.FoldSite_m73D D Ω i) (Rrest : PathElems) (π : List HStep_m61D)
      (Γk : BC.LftCtx), Rrest.length = m → F.root = root →
      Env.DescState_m73D D Δ Γ Ω i F P a u [] [] F.fld Rrest π F.τk (F.ΑD Δ Γ) Γk →
      Value.NoDropBelow_m76D D Γk F.fld Rrest u a → Env.RealDec_m82A D Δ Γ Ω := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro F Rrest π Γk hm hroot hst hnb
  subst hroot
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hP : P = F.Q₀ ++ .field F.k :: Rrest := by
    obtain ⟨-, -, hP, -⟩ := hst
    simpa using hP
  have hrd : Read F.root P u := by
    obtain ⟨-, -, -, hsp', -⟩ := hst
    rw [hP]
    exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hsp'.read_m73D)
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  by_contra hno
  have hdeep : ∀ (Γw : BC.LftCtx) (Rc R₁ : PathElems) (v_c : Value), Read F.fld Rc v_c →
      P = F.Q₀ ++ .field F.k :: (Rc ++ R₁) →
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a → Env.RealDec_m82A D Δ Γ Ω := by
    intro Γw Rc R₁ v_c hrc hP' hdrop
    obtain ⟨Q₁, T, n, αs, θ₀, τs, vs, ηs, φ, j, hj, R₂, π₂, T_d, hj', Γk', Α', hR₁, hr₁, hsp₂,
      hT, hΓ, -, -, hse, hns, -, hnb'⟩ := hdrop
    have hrK' : Read F.root (F.Q₀ ++ .field F.k :: (Rc ++ Q₁))
        (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) :=
      F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl (hrc.append hr₁))
    have hR' : P = (F.Q₀ ++ .field F.k :: (Rc ++ Q₁)) ++ .field j :: R₂ := by
      rw [hP', hR₁]
      simp
    obtain ⟨F', hroot', -, hst', hnb''⟩ := Env.descSeedAt_m82A hs F.hget F.hcur hla hsp hj hj' hR'
      hrK' hsp₂ hT hΓ hse hns hnb'
    have hlt : R₂.length < m := by
      have h1 := congrArg List.length (hP.symm.trans hP')
      have h2 : Rrest = Rc ++ R₁ := by
        rw [hP] at hP'
        simpa using hP'
      rw [← hm, h2, hR₁]
      simp only [List.length_append, List.length_cons]
      omega
    exact ihm R₂.length hlt F' R₂ π₂ Γk' rfl hroot' hst' hnb''
  have hRO : Env.ResOpen_m78A D Δ Γ Ω i F P a u (Env.RealDec_m82A D Δ Γ Ω) :=
    (⟨Env.congInOf_m82A hs F (fun h => h.dec_m82A hs) (fun h => h.step) hla hun
        ((hO.content i F P a u ha hla hun).toB hs ha hla hun) hdeep,
      hO.act i F P a u ha hla hun⟩ : Env.ResOpenIn_m78A D Δ Γ Ω i F P a u _).toResOpen hs hun
  have h73 : Env.DropOpen_m73D D Δ Γ Ω i F P a u :=
    ⟨fun R R' N Rr π' t Αn Γw' hst' hN =>
      (hno ((hO.fold i F P a u Γk Rrest ha hla hun hP hnb R R' N Rr π' t Αn Γw' hst'
        hN).step hs)).elim,
     fun R R' N Rr π' t Αn Γw' hst' hh =>
      (hno (Env.resOfDesc_m78A hs F (fun h => h.dec_m82A hs) hRO hla hun R R' N Rr π' t Αn Γw'
        hst' hh)).elim,
     Env.vmlSelf_m74D hs F hla hun, Env.drOther_m74D hs F ha hla hun⟩
  exact hno ((Env.descend_m73D hs F h73 hla hun (fun hnr => Value.endNode_m73D hwfu hun hnr) _
    Rrest rfl _ F.τk rfl [] [] F.fld π (F.ΑD Δ Γ) Γk hst).dec_m82A hs)

/-- **The coverage over the restricted classes from the open parts** (proved; round m76D's
    `Env.realCover_of_dropSelect_m76D` with `congIn` discharged). -/
theorem Env.realCover_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hopen : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.OpenCong_m82A D Δ Γ Ω) :
    Env.RealCover_m76D D Δ Γ Env.realLt3_m72D Ω₀ := by
  intro Ω hI hrel hn
  have hs := hI.realState_m68D
  have hex : ∃ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
      Ω.bindings[i]? = some (.named x, root) ∧ root.LandSubjectAt P a ∧
      i < Ω.curFrame.bindings.length ∧ a ∈ Ω.hidden ∧ ¬ root.LandedAt D Ω P a := by
    by_contra hno
    exact hn fun i x root P a hb hl hi ha => by
      by_contra hla
      exact hno ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩
  obtain ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩ := hex
  obtain ⟨hsp, u, hun, hdrop⟩ := Env.unrealized_innerDrop_m76D hs.1.toWellFormed hs.2.1
    hs.2.2.2.2.2.2.2 hb hl ha hla
  obtain ⟨F, Rrest, π, Γw, hroot, hst, hnb⟩ := Env.descSeedIn_m76D hs hb hi hla hsp hdrop
  exact Env.selectIn_m82A hs (hopen Ω hI hrel hn) hb ha hla hun hsp _ F Rrest π Γw rfl hroot hst
    hnb

/-- **The hidden phase of REAL with `congIn` proved** (round m82A, task 2): from the field
    `fold`, the sub-case `act`, the open cases of the descent inside reserved content
    (`Env.OpenCong_m82A`, at every unrealized EC state of the run) and the restricted keep
    obligation `Env.RealStepKeeps_m76D`. -/
theorem Env.hiddenPhase_m82A' {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hopen : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.OpenCong_m82A D Δ Γ Ω)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ) (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' :=
  Env.hiddenPhase_of_cover_m76D Env.realLt3_m72D Env.realLt3_m72D.wf (Env.realCover_m82A hopen)
    hkeep h₀

end BorrowCheck.LLBCA

end
