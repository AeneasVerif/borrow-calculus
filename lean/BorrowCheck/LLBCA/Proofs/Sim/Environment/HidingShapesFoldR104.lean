module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRes102c

@[expose] public section

/-! # The nested fold inside reserved content, closed (round m104D)

`reports/bc3-wD-m104.md`. Round m102D's pass `Env.callRealize_m102D` still asked, at every state
of the run, the field `contentFold` of `Env.FoldOpen_m102D`: a nested folded ADT on the subject's
path **inside the content of a live reservation** (a descent state of kind `(true, false)`). It
is closed here.

* The building blocks of round m97D's S4 are now **generic in the kind `b`** of the loan path
  (round m104D, in place; nothing is duplicated): the structure dispatch
  (`Env.foldDispatch_m87D`, `Env.foldStructAt_m87D`; Subtype-Bot is the `⊥` row of kind `b`,
  `Env.descRowBotB_m102D`, RightForget at a live lifetime the EC wrap of kind `b`,
  `Env.descRowWrapB_m82A`), the hide / in-place unfold consumers (`Env.foldStructStepJ_m97D`,
  `Env.foldStructAdtStepJ_m97D`, `Env.descUnfoldFirstJ_m97D` over
  `Env.realNestedUnfoldB_m104D`), the header retarget (`Env.descTAJ_m97D` over
  `Env.realNestedRewriteWB_m104D`) and the carried state (`Env.retargetCarry_m93`). All their
  steps are `Env.FoldFieldRewrite`s, whose path is a `Value.LoanSpineAlong` (it crosses live
  reservations, and no hard-initial-lifetime condition is asked above the node), so they are
  legal inside reserved content. `Env.HideNt_m81D` already covers structures read inside
  reserved content (its spine is a `Value.FoldedSpineAlong`, which crosses live reservations).
* After a retarget inside reserved content the carried state is a promise-descent state of
  kind `(false, false)` at a fold site **inside** the content (the retargeted fold or a deeper
  drop) with a strictly shorter rest: the content case re-enters the kind-`false` induction.
* **`Env.foldResAll_m104D`**: one strong induction on the rest of the path for the three cases
  (fold of either kind, live reservation of kind `false`); the content descent inside a
  reservation asks its `fold` only below the reservation's rest (`Env.ContentOpenLB_m104D`),
  which the induction hypothesis answers.
* **`Env.FoldOpen_m104D`** = `Env.FoldOpen_m102D` without `contentFold`
  (`Env.foldOpen102_of_m104D`), and the pass **`Env.callRealize_m104D`**. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The open parts at a state -/

/-- Proof-only (round m104D): **the open parts of the realization pass at a state** (round
    m102D's `Env.FoldOpen_m102D` without `contentFold`, which is now a theorem,
    `Env.foldOpen102_of_m104D`). Each is an explicit hypothesis of `Env.callRealize_m104D`,
    asked at every fold site and hidden subject whose path lies on the root's folded spine, out of
    activated content. All three are the index question (investigator round m101C):
    * `hideNt` — round m81D's `Env.HideNt_m81D` (also used inside reserved content: its spine
      crosses live reservations). Verdict: TRUE-argued; reduced (round m91D,
      `Env.hideNtWF_m91D`, since removed) to `BC.ForgetReplayAdt_m91D` (UNKNOWN at enums),
      `BC.CoreReplayWF_m91D` (TRUE-argued), `Env.StoredUnc_m91D` (corner c2, UNKNOWN),
      `Env.FoldTyUnc_m91D` (corner c3, UNKNOWN);
    * `botIdx` — the index fact of the `⊥` row at kind `b` (`Env.BotIndexB_m102D`; `b = true`
      is now also used by the structure dispatch inside reserved content). Verdict: FALSE as
      stated (round m101C, crates O1BOT / R-BOT); TRUE on crates PAB2C / PDR / PNF (kind `false`).
      Round m111C's pass `Env.callRealize_m111C` replaces it by the narrower `botStruct`;
    * `act` — Subtype-ReservedLoan-Activate at a non-empty filtered index, at a live reservation
      of either kind. Verdict: TRUE-argued at crate R3, UNKNOWN in general (O1 shape). -/
structure Env.FoldOpen_m104D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  hideNt : Env.HideNt_m81D D Δ Γ Ω
  botIdx : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a → Env.BotIndexB_m102D b D Δ Γ Ω i F P a u
  act : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a →
    Env.ActOpen_m102D b (Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω) D Δ Γ Ω i F P a u

/-! ## The joint induction -/

/-- **S4 of both kinds with `res`** (proved, round m104D; round m102D's `Env.foldResAll_m102D`
    extended to the content case). For any invariant `I` giving `Env.RealState_m68D` and kept by
    the restricted classes, with `Env.FoldOpen_m104D` at every `I`-state: every descent state of
    kind `(b, false)` (`b = false`: promise descent; `b = true`: inside reserved content) of a
    hidden subject on the root's folded spine out of activated content, whose node is a nested
    folded ADT — or, at `b = false`, holds a live reservation — gives a composite restricted step
    lowering `Env.lt6_m97D`. Strong induction on the rest of the path:
    * fold (either kind): structures by the dispatch of kind `b` (`Env.foldStructAt_m87D`);
      other folds by the dispatch with Subtype-Adt answered by the header retarget of kind `b`
      (`Env.descTAJ_m97D`, order-neutral), the carried state (`Env.retargetCarry_m93`: a
      kind-`(false, false)` state at a fold site of the retargeted state, strictly shorter rest)
      and the promise descent there, whose `fold` / `res` are the induction hypothesis;
    * live reservation (kind `false`): `Env.resFalseB_m104D`; the content descent's `fold` is
      asked only below the reservation's rest (the induction hypothesis at kind `true`), and a
      deeper drop is re-seeded (`Env.descSeedAtC_m97D`) and answered by the promise descent. -/
theorem Env.foldResAll_m104D {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (hIs : ∀ Ω, I Ω → Env.RealState_m68D D Δ Γ Ω)
    (hIst : ∀ Ω Ω', I Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hO : ∀ Ω, I Ω → Env.FoldOpen_m104D D Δ Γ Ω) :
    ∀ (m : Nat) (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
      (a : Lifetime) (u : Value), I Ω → a ∈ Ω.hidden → u.LandNode_m62D a →
      F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
      ∀ (b : Bool) (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
        (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
        Rrest.length ≤ m →
        Env.DescStateC_m89A b false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
        ((∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
          (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) ∨
          (b = false ∧ N.HoldsLiveRes)) →
        Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro Ω i F P a u hI ha hun hspP harl b R R' N Rrest π t Αn Γw hm hst hN
  have hs := hIs Ω hI
  have hOΩ := hO Ω hI
  /- the promise descent at a fold site `F'` of a state `Ω'` whose every state has its rest
     below `m`: its `fold` and `res` are the induction hypothesis -/
  have hPO : ∀ (Ω' : Env) (F' : Env.FoldSite_m73D D Ω' i) (Rf : PathElems), I Ω' →
      a ∈ Ω'.hidden → F'.root.FoldedSpineAlong P → ¬ F'.root.InArlArbContent P →
      P = F'.Q₀ ++ .field F'.k :: Rf → Rf.length < m →
      Env.PromOpen_m89A D Δ Γ Env.lt6_m97D Ω' i F' P a u :=
    fun Ω' F' Rf hI' ha' hsp' harl' hPf hlt =>
      ⟨fun R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ hst₃ hN₃ =>
        ihm Rf.length hlt Ω' i F' P a u hI' ha' hun hsp' harl' false R₃ R₃' N₃ Rrest₃ π₃ t₃
          Αn₃ Γw₃ (hst₃.rrest_le_m97D hPf) hst₃ (.inl hN₃),
       fun R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ hst₃ hh₃ =>
        ihm Rf.length hlt Ω' i F' P a u hI' ha' hun hsp' harl' false R₃ R₃' N₃ Rrest₃ π₃ t₃
          Αn₃ Γw₃ (hst₃.rrest_le_m97D hPf) hst₃ (.inr ⟨rfl, hh₃⟩),
       (hO Ω' hI').botIdx false i F' P a u ha' hsp' harl' hun⟩
  rcases hN with hN | ⟨rfl, hh⟩
  · /- a nested fold of either kind -/
    obtain ⟨T, n, hd, τs, vs, ηs, φ, rfl⟩ := hN
    obtain ⟨hpath, hread, -⟩ := id hst
    obtain ⟨hnwf, -⟩ :=
      Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
    obtain ⟨T_d, hT, hcons, -⟩ := hnwf
    have hbi : false = false → Env.BotRowB_m111C b Env.lt6_m97D D Δ Γ Ω i F P a u :=
      fun _ => Env.BotIndexB_m102D.toRow_m111C Env.lt6_m97D.rowLt hs F hspP harl hun
        (hOΩ.botIdx b i F P a u ha hspP harl hun)
    by_cases hstr : T_d.IsStruct_m87D
    · exact Env.foldStructAt_m87D hs hOΩ.hideNt.toAt_m113C F hspP harl hun hbi hst hT hstr
    obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hd = some (αs, θ) := by
      rcases hd with _ | ⟨αs, θ⟩
      · exact absurd (hcons.mpr rfl) (by simp)
      · exact ⟨αs, θ, rfl⟩
    refine Env.foldDispatch_m87D hs hOΩ.hideNt.toAt_m113C F hspP harl hun hbi
      ?_ _ t rfl R R' π Αn Γw hst
    intro R₁ R₁' π₁ Αn₁ Γw₁ αs' τs' T_d₂ hst₁ hT₂ hlenα hα hlenτ hτ hcall hw'
    /- the header retarget of kind `b`: an order-neutral step -/
    obtain ⟨Ω₂, hneu, hs₂, hrel₂, hcur₂, root', hget₂, hw⟩ :=
      Env.descTAJ_m97D hs F hst₁ hT₂ hlenα hα hlenτ hτ hcall hw'
    have hI₂ : I Ω₂ := hIst Ω Ω₂ hI hneu.1
    /- the carried state: kind `(false, false)`, strictly shorter rest -/
    obtain ⟨hsp₂, harl₂, F', Rf', π', Γk, hroot', hPf, hlen', hst'⟩ :=
      Env.retargetCarry_m93 hs F hst₁ hun hspP harl hs₂ hrel₂ hcur₂ hget₂ hw
    rw [← hroot'] at hsp₂ harl₂
    have ha₂ : a ∈ Ω₂.hidden := by
      rw [hrel₂.2.1]
      exact ha
    have hdec : Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω₂ :=
      Env.descendC_m89A hs₂ F'
        (Env.promOpen_m89A Env.lt6_m97D.rowLt hs₂ F' ha₂ hsp₂ harl₂ hun
          (hPO Ω₂ F' Rf' hI₂ ha₂ hsp₂ harl₂ hPf (Nat.lt_of_lt_of_le hlen' hm)))
        hsp₂ harl₂ hun (hst'.hend_m102D hs₂ hsp₂ hun) _ Rf' rfl _ F'.τk rfl [] [] F'.fld π'
        (F'.ΑD Δ Γ) Γk hst'
    exact Env.RealDecL_m89A.afterNeutralJ_m97D hs (.single hneu) hdec
  · /- a live reservation of kind `false`: the content's `fold` below its rest is the
       induction hypothesis at kind `true`; a deeper drop is a fresh promise descent -/
    refine Env.resFalseB_m104D hs F (fun h => h.decL_m89A Env.lt6_m97D.rowLt hs)
      (fun h => h.decL_m89A Env.lt6_m97D.rowLt) ha hspP harl hun (hst.hend_m102D hs hspP hun)
      (hOΩ.act false i F P a u ha hspP harl hun) hst hh ?_ ?_
    · intro B hB
      exact ⟨fun R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ hle₃ hst₃ hN₃ =>
          ihm B (by omega) Ω i F P a u hI ha hun hspP harl true R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃
            hle₃ hst₃ (.inl hN₃),
        Env.descRowBotB_m102D Env.lt6_m97D.rowLt hs F hspP harl hun
          (hOΩ.botIdx true i F P a u ha hspP harl hun),
        hOΩ.act true i F P a u ha hspP harl hun⟩
    · intro Γw' Rc R₁ v_c hlt hrc hP' hdrop
      obtain ⟨Q₁, T, n, αs, θ₀, τs, vs, ηs, φ, j, hj, R₂, π₂, T_d, hj', Γk', Α', hR₁, hr₁, hsp₂,
        hT, hΓ, -, -, hse, hns, -, -⟩ := hdrop
      have hrK' : Read F.root (F.Q₀ ++ .field F.k :: (Rc ++ Q₁))
          (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) :=
        F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl (hrc.append hr₁))
      have hR' : P = (F.Q₀ ++ .field F.k :: (Rc ++ Q₁)) ++ .field j :: R₂ := by
        rw [hP', hR₁]
        simp
      obtain ⟨F', hroot', -, -, hst'⟩ := Env.descSeedAtC_m97D hs F.hget F.hcur hspP hj hj' hR'
        hrK' hsp₂ hT hΓ hse hns
      have hlt₂ : R₂.length < m := by
        have h1 : R₁.length = Q₁.length + 1 + R₂.length := by
          rw [hR₁]
          simp only [List.length_append, List.length_cons]
          omega
        omega
      have hsp' : F'.root.FoldedSpineAlong P := by
        rw [hroot']
        exact hspP
      have harl' : ¬ F'.root.InArlArbContent P := by
        rw [hroot']
        exact harl
      have hPf : P = F'.Q₀ ++ .field F'.k :: R₂ := by
        obtain ⟨-, -, hP₂, -⟩ := hst'
        simpa using hP₂
      exact Env.descendC_m89A hs F'
        (Env.promOpen_m89A Env.lt6_m97D.rowLt hs F' ha hsp' harl' hun
          (hPO Ω F' R₂ hI ha hsp' harl' hPf hlt₂))
        hsp' harl' hun (hst'.hend_m102D hs hsp' hun) _ R₂ rfl _ F'.τk rfl [] [] F'.fld π₂
        (F'.ΑD Δ Γ) Γk' hst'

/-- **Round m102D's open parts from round m104D's** (proved): `Env.FoldOpen_m102D` at every
    `I`-state, its field `contentFold` being `Env.foldResAll_m104D` at kind `true`. -/
theorem Env.foldOpen102_of_m104D {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (hIs : ∀ Ω, I Ω → Env.RealState_m68D D Δ Γ Ω)
    (hIst : ∀ Ω Ω', I Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hO : ∀ Ω, I Ω → Env.FoldOpen_m104D D Δ Γ Ω) {Ω : Env} (hI : I Ω) :
    Env.FoldOpen_m102D D Δ Γ Ω :=
  ⟨(hO Ω hI).hideNt, (hO Ω hI).botIdx, (hO Ω hI).act,
    fun i F P a u ha hspP harl hun R R' N Rrest π t Αn Γw hst hN =>
      Env.foldResAll_m104D I hIs hIst hO _ Ω i F P a u hI ha hun hspP harl true R R' N Rrest π t
        Αn Γw le_rfl hst (.inl hN)⟩

/-! ## The pass -/

/-- **The realization pass before a call, with the content fold closed** (proved, round m104D,
    from the named open parts below; round m102D's `Env.callRealize_m102D` with `contentFold`
    discharged by `Env.foldOpen102_of_m104D`). The side invariant `I` is abstract
    (`I := fun _ => True` is admissible).

    Hypotheses, asked only at the EC states of the run related to the start and satisfying `I`:
    * `hkeep` — `Env.RealStepKeeps_m76D` (every restricted step keeps the EC `sim_inv` and the
      relation). Verdict: open — round m75D proved it for `rewriteK`, `dres`, `arl` up to
      `fks_view_all`; that conjunct is FALSE at BC-reachable states (rounds m88B, m93B) and its
      replacement is under attack (rounds m99B, m103B);
    * `hI`, `h₀` — the side invariant (trivial at `I := True`);
    * `hO` — `Env.FoldOpen_m104D` (verdicts in its docstring): `hideNt` (TRUE-argued; m91D's
      four hypotheses), `botIdx` of both kinds (TRUE on the crates, UNKNOWN in general), `act`
      of both kinds (TRUE-argued at crate R3, UNKNOWN in general) — all three the index question
      (round m101C).
    No longer asked: round m102D's `contentFold` (a nested fold inside reserved content; closed by
    the kind-`b` dispatch, retarget and carried state, `Env.foldResAll_m104D`).
    Superseded by round m111C's `Env.callRealize_m111C` (`botIdx`, FALSE as stated, replaced by the
    narrower `botStruct`). -/
theorem Env.callRealize_m104D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpen_m104D D Δ Γ Ω) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ := by
  let J : Env → Prop := fun Ω =>
    Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ I Ω ∧ Env.RealRel_m68D Ω₀ Ω
  have hJs : ∀ Ω, J Ω → Env.RealState_m68D D Δ Γ Ω := fun Ω hJ => hJ.1.realState_m68D
  have hJst : ∀ Ω Ω', J Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → J Ω' := by
    intro Ω Ω' hJ hst
    obtain ⟨-, hinv', hrel'⟩ := hkeep Ω Ω' hJ.1 hst
    exact ⟨hinv', hI Ω Ω' hJ.1 hJ.2.1 hst, hJ.2.2.trans hrel'⟩
  have hJO : ∀ Ω, J Ω → Env.FoldOpen_m104D D Δ Γ Ω := fun Ω hJ => hO Ω hJ.1 hJ.2.1 hJ.2.2
  exact Env.callRealize_m102D I hkeep hI h₀ (fun Ω hinv hi hrel =>
    Env.foldOpen102_of_m104D J hJs hJst hJO ⟨hinv, hi, hrel⟩)

end BorrowCheck.LLBCA

end
