module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesProm89Sel

@[expose] public section

/-! # The joint pass over one abstract measure (round m89A, P2 assembly)

`reports/bc3-wA-m89.md`. Round m79C's single pass (`Env.callRealizeEC_of_joint_m79C`) needs both
halves' coverage over **one** step relation and **one** measure. The hidden half of round m82A
(`Env.selectIn_m82A`, `Env.realCover_m82A`) is over `Env.realLt3_m72D`, which the `⊥` wrap raises;
here it is restated over any measure of the interface `Env.RowLt_m89A` (same proof: its rows go
through `Env.RowAt_m73D.decL_m89A` / `Env.RowAtR_m82A.decL_m89A`), with its open parts
(`Env.OpenCongL_m89A`: `fold`, `act`, the content cases) stated with the goal "a decrease of the
measure". Then **`Env.callRealizeEC_m89A`**: `HiddenRealized ∧ PromiseRealized` before a call from
the open parts of both halves and the step-keeping obligation `Env.RealStepKeeps_m76D`;
round m97D: the instance is at round m92C's single order (`Env.callRealize_m97D`,
`HidingShapesOrder97c.lean`; the instance `Env.callRealizeEC4P_m89A` at `Env.realLt4P_m89A` was
deleted). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The hidden half over the interface -/

/-- Proof-only (round m89A): **the open parts of the hidden half for the measure `lt`** (round
    m82A's `Env.OpenCong_m82A` with the goal "a decrease of `lt`"):
    * `fold` — round m76D's field `fold` (nested folded ADT on the path; UNKNOWN). Round m82A's
      field asks for a composite row (`Env.RowAt_m76D`: neutral steps, then a row); its neutral
      steps keep round m72D's counts, and for `Env.realLt4P_m89A` they would also have to keep
      `Env.openNodesP_m79C` (the nested retarget / unfold keep the fields: argued, not proved).
      Round m97D: at round m92C's order this field is proved (`Env.openCongL_m97D`, from S4
      `Env.foldFieldAll_m93` and the open parts `Env.FoldOpen_m97D`);
    * `act` — round m78A's sub-case (i), Activate at a non-empty filtered index (TRUE-argued at
      crate R3, UNKNOWN in general);
    * `content` — the open cases of the descent inside reserved content (`Env.ContentOpen_m82A`). -/
structure Env.OpenCongL_m89A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (lt : Env → Env → Prop) (Ω : Env) : Prop where
  fold : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (Γk : BC.LftCtx) (Rf : PathElems),
    a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    P = F.Q₀ ++ .field F.k :: Rf → Value.NoDropBelow_m76D D Γk F.fld Rf u a →
    ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
      Env.RealDecL_m89A D Δ Γ lt Ω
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
      BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn ≠ ∅ → Env.RealDecL_m89A D Δ Γ lt Ω
  content : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    Env.ContentOpen_m82A D Δ Γ Ω i F P a u

/-- **The hidden selection over the interface** (round m82A's `Env.selectIn_m82A` with the goal
    "a decrease of `lt`"; same proof). -/
theorem Env.selectInL_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {lt : Env → Env → Prop}
    (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (hO : Env.OpenCongL_m89A D Δ Γ lt Ω) {i : Nat} {x : String}
    {root : Value} {P : PathElems} {a : Lifetime} {u : Value}
    (hb : Ω.bindings[i]? = some (.named x, root))
    (ha : a ∈ Ω.hidden) (hla : ¬ root.LandedAt D Ω P a) (hun : u.LandNode_m62D a)
    (hsp : root.FoldedSpineAlong P) :
    ∀ (m : Nat) (F : Env.FoldSite_m73D D Ω i) (Rrest : PathElems) (π : List HStep_m61D)
      (Γk : BC.LftCtx), Rrest.length = m → F.root = root →
      Env.DescState_m73D D Δ Γ Ω i F P a u [] [] F.fld Rrest π F.τk (F.ΑD Δ Γ) Γk →
      Value.NoDropBelow_m76D D Γk F.fld Rrest u a → Env.RealDecL_m89A D Δ Γ lt Ω := by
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
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a → Env.RealDecL_m89A D Δ Γ lt Ω := by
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
    have hlt' : R₂.length < m := by
      have h2 : Rrest = Rc ++ R₁ := by
        rw [hP] at hP'
        simpa using hP'
      rw [← hm, h2, hR₁]
      simp only [List.length_append, List.length_cons]
      omega
    exact ihm R₂.length hlt' F' R₂ π₂ Γk' rfl hroot' hst' hnb''
  have hRO : Env.ResOpen_m78A D Δ Γ Ω i F P a u (Env.RealDecL_m89A D Δ Γ lt Ω) :=
    (⟨Env.congInOf_m82A hs F (fun h => h.decL_m89A hlt hs) (fun h => h.decL_m89A hlt) hla hun
        ((hO.content i F P a u ha hla hun).toB hs ha hla hun) hdeep,
      hO.act i F P a u ha hla hun⟩ : Env.ResOpenIn_m78A D Δ Γ Ω i F P a u _).toResOpen hs hun
  have h73 : Env.DropOpen_m73D D Δ Γ Ω i F P a u :=
    ⟨fun R R' N Rr π' t Αn Γw' hst' hN =>
      (hno (hO.fold i F P a u Γk Rrest ha hla hun hP hnb R R' N Rr π' t Αn Γw' hst' hN)).elim,
     fun R R' N Rr π' t Αn Γw' hst' hh =>
      (hno (Env.resOfDesc_m78A hs F (fun h => h.decL_m89A hlt hs) hRO hla hun R R' N Rr π' t Αn
        Γw' hst' hh)).elim,
     Env.vmlSelf_m74D hs F hla hun, Env.drOther_m74D hs F ha hla hun⟩
  exact hno (Env.RowAt_m73D.decL_m89A hlt hs (Env.descend_m73D hs F h73 hla hun
    (fun hnr => Value.endNode_m73D hwfu hun hnr) _ Rrest rfl _ F.τk rfl [] [] F.fld π (F.ΑD Δ Γ) Γk
    hst))

/-- **The hidden coverage over the interface** (round m82A's `Env.realCover_m82A` with the goal
    "a decrease of `lt`"). -/
theorem Env.hiddenCoverL_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {lt : Env → Env → Prop}
    (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (hO : Env.OpenCongL_m89A D Δ Γ lt Ω) (hn : ¬ Env.HiddenRealized_m65D D Ω) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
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
  exact Env.selectInL_m89A hlt hs hO hb ha hla hun hsp _ F Rrest π Γw rfl hroot hst hnb

/-! ## The joint pass -/

/-- **REAL before a call from the open parts of both halves** (round m79C's single pass, P2
    assembly): for any measure of the interface, if every step of the restricted classes keeps
    the EC `sim_inv` and the relation (`Env.RealStepKeeps_m76D`), the hidden half's open parts
    hold at every EC state of the run missing `HiddenRealized`, and the promise half's open parts
    hold at every EC state of the run missing `PromiseRealized`, then REAL reaches
    `HiddenRealized ∧ PromiseRealized` (`Env.CallRealizeEC_m68D`). No step is asked to keep either
    half. -/
theorem Env.callRealizeEC_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hH : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.OpenCongL_m89A D Δ Γ lt Ω)
    (hP : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.PromiseRealized_m65D D Ω → Env.PromOpenAll_m89A D Δ Γ lt Ω) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ :=
  Env.callRealizeEC_of_joint_m79C (Relation.TransGen (Env.RealStepClass_m75D D Δ Γ)) lt hlt.wf
    (fun _ _ hI hst => hkeep.transGen hst hI)
    (Env.jointCover_of_halves_m79C
      (fun Ω hI hrel hn => Env.hiddenCoverL_m89A hlt hI.realState_m68D (hH Ω hI hrel hn) hn)
      (fun Ω hI hrel _ hn => Env.promiseSelect_m89A hlt hI.realState_m68D hn (hP Ω hI hrel hn)))

end BorrowCheck.LLBCA

end
