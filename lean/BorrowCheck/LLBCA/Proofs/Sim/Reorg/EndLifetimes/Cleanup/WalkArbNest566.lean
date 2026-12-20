module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbC5W547
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ArbLeafA543

/-!
# C5-FAA: RAISE-DR through nested activated reserved borrows, any depth (round m566A)

`reports/bc3-wA-m566.md`; m551C's walk twin HG-A″W (`reports/bc3-wC-m551.md` cp. 2, 4): a failing
current-frame ARB-direct subject `M` below an activated reserved borrow `ARB_n` nested in
`ARB_{n-1}` … nested in `ARB_1`, itself at a visible path of a fold field (or in the content of an
activated reserved borrow keeping its stored types), where EVERY stored current is stale. The
RAISE-DR chain (`Value.RaiseDR_m385I`) already passes nested activated reserved borrows (`arbStep`
over `arbLeaf` / `arbLeafA`); round m431B's C5 data (`Env.ArbC5FoldData_m431B`,
`Env.ArbC5ArbData_m431B`), round m547A's C5-W and round m543A's `Env.ArbLeafAData_m543A` only cover
depth one. Here:

* `BC.Ty.RaiseImg_m431B.facts_m566A` — the raise facts read off a lockstep image (C5's case
  analysis, factored);
* `Value.deadWrapLeafG_m566A` — the Dead-Right leaf of any node from its BC data, context-generic;
* `Value.ArbNest_m566A` — the depth-n datum: the content of a raised activated reserved borrow, its
  lockstep against the RAISED stored typing, reaching the leaf node (`leaf`: a subject whose image
  satisfies a leaf condition discharged by the caller; `drLeaf`: a Dead-Right image, DR-ARB;
  `resLeaf`: a reservation leaf, `arbLeafA`) or the next activated reserved borrow, whose stored
  current is raised by the image (`arb`);
* `Value.ArbNest_m566A.chain` — from the datum, the new content, its re-check against the raised
  typing and the RAISE-DR chain at ANY enclosing activated reserved borrow, by induction;
* `Env.nestLeaf_m566A` — the discharger of C5's leaf condition at a walk state (a `⊥` / Dead-Right
  image, a congruence refuted by DG-3 / IFHC, or C5-W's wrap `W` at a non-peelable non-borrow image);
* `Env.PostWalkStepRD_m385I.of_foldNest_m566A`, `.of_arbAnchorNest_m566A` — the two anchors (a
  fold keeping its header; an activated reserved borrow keeping its stored types);
* the data at the walk's ARB dispatch: `Env.ArbC5NestData_m566A` (fold anchor, subject `M`),
  `Env.ArbC5ArbNestData_m566A` (activated anchor, subject `M`) and `Env.ArbNestStepData_m566A`
  (either anchor, `drLeaf` / `resLeaf` leaves, untied to the subject), each with its step.

Depth one of the first is C5's AR-RAISE together with C5-W; depth two is HG-A″W.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The raise facts of a lockstep image** (round m566A; C5's case analysis of
    `Env.ArbC5FoldData_m431B.step`, factored): the container's typing `τ` (well formed, valid,
    dead-good under `G`) followed by the lockstep to an activated reserved borrow
    `&a res τ_p₁ β τ_f` reaches the image `u`, which raises the stored current to `τ_p'` with an
    empty filtered index. Then `τ_p₁ ≤ τ_p'` at `∅`, `τ_p'` is compatible with `τ_f`, well formed
    and valid, the raised stored typing `&β mut (τ_f | τ_p')` is dead-good under `G`, and the raised
    node is below the image. -/
theorem BC.Ty.RaiseImg_m431B.facts_m566A {Δ : TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {G : Prop} {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {R : PathElems}
    (hL : Value.LockX_m431B D Δ.toBC Γ Α v τ R Α' u) (hwτ : τ.WellFormed D Δ.toBC)
    (hvτ : τ.ValidLifetimes Γ) (hgτ : G → BC.Ty.DeadGood_m256A D Δ.toBC Γ τ)
    {a β : Option Lifetime} {τ_p₁ τ_f τ_p' : BC.Ty} (hwp₁ : τ_p₁.WellFormed D Δ.toBC)
    (hRI : BC.Ty.RaiseImg_m431B D Δ.toBC Γ Α' a β τ_p₁ τ_f u τ_p')
    (hfe : BC.LftSet.filterLe Γ β Α' = ∅) :
    BC.SubtypeTF D Δ.toBC Γ ∅ τ_p₁ τ_p' ∧ BC.Compat D τ_p' τ_f ∧ τ_p'.WellFormed D Δ.toBC ∧
      τ_p'.ValidLifetimes Γ ∧ (G → BC.Ty.DeadGood_m256A D Δ.toBC Γ (.mutBorrow β τ_f τ_p')) ∧
      ∀ c', BC.SubtypeTF D Δ.toBC Γ Α' (Value.activatedResBorrow a τ_p' β τ_f c').toBC u := by
  have hwu := hL.wellFormed hD hwτ
  have hvu := hL.allValid hvτ
  rcases hRI with ⟨a', β', τ_f', rfl, hle, hge, hcp, hff⟩ | ⟨hda, γ, P, rfl, hge, hcp, hPf⟩
  · /- congruence: the image's current -/
    obtain ⟨hcuF, hwp', hwf', -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwu
    obtain ⟨-, -, hvp', -⟩ := BC.Ty.ValidLifetimes_resBorrow.mp hvu
    rw [hfe] at hcp
    refine ⟨hcp, hcuF.trans (hff.toSubtype.toCompat hD hwf'), hwp', hvp', fun hG => ?_, fun c' => ?_⟩
    · have hgN : BC.Ty.DeadGood_m256A D Δ.toBC Γ
          (.mutBorrow (BC.LftVar.ofOpt β') τ_f' τ_p') := by
        obtain ⟨P', hP'⟩ := hL.gpath (ok := fun g => ¬ BC.LftDead Γ g)
        have h2 := hP'.append (.resBorrow .nil)
        simp only [BC.LftVar.monadLift_eq_ofOpt] at h2
        exact (hgτ hG).along h2
      have := BC.Ty.DeadGood_m256A.mutBorrow_m431B (β := β) (p := τ_f) (c := τ_p')
        (fun hdβ => BC.Subtype.trans (hgN.apply .nil (BC.LftDead.leDead hdβ hge))
          hff.toSubtype)
        (hgN.along (.mutBorrow .nil))
      simpa only [BC.LftVar.monadLift_eq_ofOpt] using this
    · simp only [Value.toBC]
      exact .resBorrow rfl rfl hle hge (.refl rfl) hff hwf'
  · /- activation: the image's content type -/
    obtain ⟨hcPC, hwP, hwp', -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwu
    obtain ⟨-, -, hvp'⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hvu
    rw [hfe] at hcp
    refine ⟨BC.Subtype.toTransFree hD hwp₁ hcp, hcPC.symm.trans (hPf.toCompat hD hwP), hwp', hvp',
      fun hG => ?_, fun c' => ?_⟩
    · have hgN : BC.Ty.DeadGood_m256A D Δ.toBC Γ (.mutBorrow γ P τ_p') := by
        obtain ⟨P', hP'⟩ := hL.gpath (ok := fun g => ¬ BC.LftDead Γ g)
        exact (hgτ hG).along hP'
      have hgN' : BC.Ty.DeadGood_m256A D Δ.toBC Γ (.mutBorrow (BC.LftVar.ofOpt γ) P τ_p') := by
        simpa only [BC.LftVar.monadLift_eq_ofOpt] using hgN
      have := BC.Ty.DeadGood_m256A.mutBorrow_m431B (β := β) (p := τ_f) (c := τ_p')
        (fun hdβ => BC.Subtype.trans (hgN'.apply .nil (BC.LftDead.leDead hdβ hge)) hPf)
        (hgN'.along (.mutBorrow .nil))
      simpa only [BC.LftVar.monadLift_eq_ofOpt] using this
    · simp only [Value.toBC]
      exact .resBorrowLeft rfl hda (.mutBorrow rfl rfl hge (BC.Subtype.toTransFree hD hwP hPf)
        (.refl rfl) hwP)

/-- **The Dead-Right leaf of a node from its BC data, context-generic** (round m566A;
    `Env.deadWrapLeaf_m428B` with the node's validity, hidden-liveness and dead anchors given
    instead of read off a binding). -/
theorem Value.deadWrapLeafG_m566A {Δ : TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {Α' : BC.LftSet} {C : Value} (hCwf : C.WellFormed D Δ Γ Α') (halC : C.AllValidLifetimes Γ)
    (hHL : C.HiddenLive Γ) (hanc : C.AnchorsDead Γ) {β' : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hfB : BC.Forgettable D Δ.toBC Γ Α' false C.toBC) (hd : BC.LftDead Γ β')
    (hcomp : BC.Compat D C.toBC (.mutBorrow β' τ'_p τ'_c))
    (hwT : (BC.Ty.mutBorrow β' τ'_p τ'_c).WellFormed D Δ.toBC)
    (hvT : (BC.Ty.mutBorrow β' τ'_p τ'_c).ValidLifetimes Γ) :
    (∀ Λ, Subtype D Δ Γ Α' Λ C (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C))) ∧
      (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).WellFormed D Δ Γ Α' ∧
      (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).AllValidLifetimes Γ := by
  have hforg : Forgettable D Δ Γ Α' false C :=
    Forgettable.of_toBC hD hCwf halC rfl hfB hHL hanc
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwT
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hvT
  have hcompT : CompatType D C (.mutBorrow β' τ'_p τ'_c) := hcomp
  refine ⟨fun _ => .mutBorrowDeadRight rfl hd (.refl rfl) hforg hpc hcompT, ?_,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halC⟩⟩
  unfold Value.WellFormed
  exact ⟨hpc, hd, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hCwf⟩

/-- Proof-only (round m566A): **the depth-n C5 datum** — the content `c` of a raised activated
    reserved borrow at the index `Α`, typed against its RAISED stored typing `τ` by the extended
    lockstep (`Value.LockX_m431B`), reaching the leaf node `C`:
    * `leaf`: along a visible path, at an image satisfying the leaf condition `Lc` (the caller
      discharges it: C5's leaf at the subject `M`);
    * `drLeaf`: a node holding an open borrow at a Dead-Right image (DR-ARB at depth n);
    * `resLeaf`: a reservation leaf of `Value.ArbLeafAData_m543A` (WRAP-V-RES / DEMOTE), the new
      content re-checked against `τ` (`arbLeafA` at depth n);
    * `arb`: along a visible path, the next activated reserved borrow, whose stored current the image
      raises with an empty filtered index (`BC.Ty.RaiseImg_m431B`), the datum continuing in ITS
      content against ITS raised stored typing. -/
inductive Value.ArbNest_m566A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Lc : BC.LftSet → BC.Ty → Prop) : BC.LftSet → Value → BC.Ty → PathElems → Value → Prop
  | leaf {Α : BC.LftSet} {c : Value} {τ : BC.Ty} {P : PathElems} {M : Value} {Α'' : BC.LftSet}
      {u_M : BC.Ty} :
      c.VisibleAlong P → Read c P M → M.HasOpenMb →
      Value.LockX_m431B D Δ.toBC Γ Α c τ P Α'' u_M → BC.SubtypeTF D Δ.toBC Γ Α'' M.toBC u_M →
      Lc Α'' u_M → Value.ArbNest_m566A D Δ Γ Lc Α c τ P M
  | drLeaf {Α : BC.LftSet} {c : Value} {τ : BC.Ty} {P : PathElems} {C : Value} {Α'' : BC.LftSet}
      {β' : Option Lifetime} {τ'_p τ'_c : BC.Ty} :
      c.LoanSpineAlong false P → Read c P C → C.HasOpenMb →
      Value.LockX_m431B D Δ.toBC Γ Α c τ P Α'' (.mutBorrow β' τ'_p τ'_c) → BC.LftDead Γ β' →
      BC.Forgettable D Δ.toBC Γ (Value.alphaAt Γ Α c P) false C.toBC →
      BC.Compat D C.toBC (.mutBorrow β' τ'_p τ'_c) → Value.ArbNest_m566A D Δ Γ Lc Α c τ P C
  | resLeaf {Α : BC.LftSet} {c : Value} {τ : BC.Ty} {P : PathElems} {C d : Value} :
      c.LoanSpineAlong false P → Read c P C → C.HasOpenMb →
      Value.ArbLeafAData_m543A D Δ Γ (Value.alphaAt Γ Α c P) C d →
      (∀ c', Write c P d c' → BC.Subtype D Δ.toBC Γ Α c'.toBC τ) →
      Value.ArbNest_m566A D Δ Γ Lc Α c τ P C
  | arb {Α : BC.LftSet} {c : Value} {τ : BC.Ty} {R P : PathElems} {a β : Option Lifetime}
      {τ_p₁ τ_f : BC.Ty} {c₁ : Value} {Α' : BC.LftSet} {u τ_p' : BC.Ty} {C : Value} :
      c.VisibleAlong R → Read c R (.activatedResBorrow a τ_p₁ β τ_f c₁) →
      Value.LockX_m431B D Δ.toBC Γ Α c τ R Α' u →
      BC.Ty.RaiseImg_m431B D Δ.toBC Γ Α' a β τ_p₁ τ_f u τ_p' →
      BC.LftSet.filterLe Γ β Α' = ∅ →
      Value.ArbNest_m566A D Δ Γ Lc (Value.alphaAt Γ Α c R) c₁ (.mutBorrow β τ_f τ_p') P C →
      Value.ArbNest_m566A D Δ Γ Lc Α c τ (R ++ .loan :: P) C

namespace Value.ArbNest_m566A

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Lc : BC.LftSet → BC.Ty → Prop}

/-- The datum's path reads the leaf node. -/
theorem read {Α : BC.LftSet} {c : Value} {τ : BC.Ty} {P : PathElems} {C : Value}
    (h : Value.ArbNest_m566A D Δ Γ Lc Α c τ P C) : Read c P C := by
  induction h with
  | leaf _ hr => exact hr
  | drLeaf _ hr => exact hr
  | resLeaf _ hr => exact hr
  | arb _ hru _ _ _ _ ih => exact hru.append (Read.cons_iff.mpr ⟨_, rfl, ih⟩)

/-- The datum's path crosses no `⊥`. -/
theorem bot_not_mem {Α : BC.LftSet} {c : Value} {τ : BC.Ty} {P : PathElems} {C : Value}
    (h : Value.ArbNest_m566A D Δ Γ Lc Α c τ P C) : PathElem.bot ∉ P := by
  induction h with
  | @leaf _ _ _ P _ _ _ hv =>
      exact (Value.LoanSpineAlong.foldedSpine P (Value.VisibleAlong.loanSpine P hv)).var_bot_not_mem.2
  | @drLeaf _ _ _ P _ _ _ _ _ hP => exact (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2
  | @resLeaf _ _ _ P _ _ hP => exact (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2
  | @arb _ _ _ R _ _ _ _ _ _ _ _ _ _ hv _ _ _ _ _ ih =>
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
      exact ⟨(Value.LoanSpineAlong.foldedSpine R
        (Value.VisibleAlong.loanSpine R hv)).var_bot_not_mem.2, ih⟩

/-- **The depth-n chain** (round m566A): from the datum at the content `c` (well formed at `Α`,
    hidden-live, valid, with dead anchors) against the raised typing `τ` (well formed, valid,
    dead-good under `G`) and a discharger of the leaf condition at the leaf node (giving its
    Dead-Right leaf and the wrap's image below the lockstep's), there is a new content `c'`, well
    formed, re-checked against `τ`, such that EVERY enclosing activated reserved borrow whose stored
    current is raised by BC Subtype-ReservedBorrow (old and new well formed, future valid) has a
    RAISE-DR chain to its new value (`arbLeaf` / `arbLeafA` at the innermost, `arbStep` above). -/
theorem chain (hD : D.WellFormed) {G : Prop} {Α : BC.LftSet} {c : Value} {τ : BC.Ty}
    {P : PathElems} {C : Value} (h : Value.ArbNest_m566A D Δ Γ Lc Α c τ P C)
    (hdis : ∀ {Α₀ : BC.LftSet} {c₀ : Value} {τ₀ : BC.Ty} {P₀ : PathElems} {Α'' : BC.LftSet}
        {u_M : BC.Ty}, c₀.WellFormed D Δ Γ Α₀ → c₀.LoanSpineAlong false P₀ → Read c₀ P₀ C →
        Value.LockX_m431B D Δ.toBC Γ Α₀ c₀ τ₀ P₀ Α'' u_M → τ₀.WellFormed D Δ.toBC →
        τ₀.ValidLifetimes Γ → (G → BC.Ty.DeadGood_m256A D Δ.toBC Γ τ₀) →
        BC.SubtypeTF D Δ.toBC Γ Α'' C.toBC u_M → Lc Α'' u_M →
        ∃ (β' : Option Lifetime) (τ'_p τ'_c : BC.Ty),
          (∀ Λ, Subtype D Δ Γ (Value.alphaAt Γ Α₀ c₀ P₀) Λ C
            (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C))) ∧
          (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).WellFormed D Δ Γ
            (Value.alphaAt Γ Α₀ c₀ P₀) ∧
          (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).AllValidLifetimes Γ ∧
          BC.SubtypeTF D Δ.toBC Γ Α''
            (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).toBC u_M)
    (hwfc : c.WellFormed D Δ Γ Α) (hHL : c.HiddenLive Γ) (hal : c.AllValidLifetimes Γ)
    (hanc : c.AnchorsDead Γ) (hwτ : τ.WellFormed D Δ.toBC) (hvτ : τ.ValidLifetimes Γ)
    (hgτ : G → BC.Ty.DeadGood_m256A D Δ.toBC Γ τ) :
    ∃ c', c'.WellFormed D Δ Γ Α ∧ BC.Subtype D Δ.toBC Γ Α c'.toBC τ ∧
      ∀ (a β : Option Lifetime) (τ_p τ_p' τ_f : BC.Ty),
        BC.Subtype D Δ.toBC Γ Α (.resBorrow a τ_p β τ_f) (.resBorrow a τ_p' β τ_f) →
        τ_p'.ValidLifetimes Γ → τ_f.ValidLifetimes Γ →
        (Value.activatedResBorrow a τ_p β τ_f c).WellFormed D Δ Γ Α →
        (Value.activatedResBorrow a τ_p' β τ_f c').WellFormed D Δ Γ Α →
        Value.RaiseDR_m385I D Δ Γ Α (.activatedResBorrow a τ_p β τ_f c)
          (.activatedResBorrow a τ_p' β τ_f c') (.loan :: P) C := by
  induction h with
  | @leaf Α₀ c₀ τ₀ P₀ M Α'' u_M hvis hrM hm hLc hleafM hLcase =>
      have hP := Value.VisibleAlong.loanSpine P₀ hvis
      obtain ⟨β', τ'_p, τ'_c, hleaf, hdwf, hdval, hlf⟩ :=
        hdis hwfc hP hrM hLc hwτ hvτ hgτ hleafM hLcase
      obtain ⟨c', hwP⟩ := read_write_exists hrM (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some M))
      have hsubc : ∀ Λ, c₀.loanSet ⊆ Λ → Subtype D Δ Γ Α₀ Λ c₀ c' := fun Λ hΛ =>
        Subtype.write_spine hD P₀ hP (fun h => absurd h Bool.false_ne_true) hwfc hrM hwP hΛ
          fun Λ' _ => hleaf Λ'
      have hwfcn : c'.WellFormed D Δ Γ Α₀ :=
        hwP.wellFormed_strict hwfc (hwfc.subtype (hHL := hHL) hD (hsubc _ subset_rfl)) hdwf
      exact ⟨c', hwfcn, (hLc.rebuild hwP hlf).toSubtype,
        fun a β τ_p τ_p' τ_f hraise hvτ' _ hwfu hwfu' =>
          .arbLeaf hraise hvτ' hwfu hP hrM hwP hleaf hdval hwfu' hm⟩
  | @drLeaf Α₀ c₀ τ₀ P₀ C₀ Α'' β' τ'_p τ'_c hP hrC hm hLc hd hfB hcomp =>
      have hPf := Value.LoanSpineAlong.foldedSpine P₀ hP
      have hCwf := Value.WellFormed.read_at_spine hrC hwfc hPf
      have halC : C₀.AllValidLifetimes Γ := hal.read hrC
      have hHLC : C₀.HiddenLive Γ := fun η hη => hHL η (Read.hidden_subset hrC η hη)
      have hancC : C₀.AnchorsDead Γ := Read.anchorsDead hrC hPf.var_bot_not_mem.2 hanc
      obtain ⟨hleaf, hdwf, hdval⟩ := Value.deadWrapLeafG_m566A hD hCwf halC hHLC hancC hfB hd
        hcomp (hLc.wellFormed hD hwτ) (hLc.allValid hvτ)
      obtain ⟨c', hwP⟩ := read_write_exists hrC (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C₀))
      have hsubc : ∀ Λ, c₀.loanSet ⊆ Λ → Subtype D Δ Γ Α₀ Λ c₀ c' := fun Λ hΛ =>
        Subtype.write_spine hD P₀ hP (fun h => absurd h Bool.false_ne_true) hwfc hrC hwP hΛ
          fun Λ' _ => hleaf Λ'
      have hwfcn : c'.WellFormed D Δ Γ Α₀ :=
        hwP.wellFormed_strict hwfc (hwfc.subtype (hHL := hHL) hD (hsubc _ subset_rfl)) hdwf
      have hlf : BC.SubtypeTF D Δ.toBC Γ Α''
          (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C₀)).toBC (.mutBorrow β' τ'_p τ'_c) :=
        .refl (by simp [Value.toBC])
      exact ⟨c', hwfcn, (hLc.rebuild hwP hlf).toSubtype,
        fun a β τ_p τ_p' τ_f hraise hvτ' _ hwfu hwfu' =>
          .arbLeaf hraise hvτ' hwfu hP hrC hwP hleaf hdval hwfu' hm⟩
  | @resLeaf Α₀ c₀ τ₀ P₀ C₀ d hP hrC hm hdat hre =>
      have hPf := Value.LoanSpineAlong.foldedSpine P₀ hP
      have hCwf := Value.WellFormed.read_at_spine hrC hwfc hPf
      have halC : C₀.AllValidLifetimes Γ := hal.read hrC
      have hHLC : C₀.HiddenLive Γ := fun η hη => hHL η (Read.hidden_subset hrC η hη)
      have hancC : C₀.AnchorsDead Γ := Read.anchorsDead hrC hPf.var_bot_not_mem.2 hanc
      obtain ⟨hleaf, hsubL, hdwf, hdal⟩ := hdat.leaf hD hCwf halC hHLC hancC
      obtain ⟨c', hwP⟩ := read_write_exists hrC d
      have hsubc : ∀ Λ, c₀.loanSet ⊆ Λ → Subtype D Δ Γ Α₀ Λ c₀ c' := fun Λ hΛ =>
        Subtype.write_spine hD P₀ hP (fun h => absurd h Bool.false_ne_true) hwfc hrC hwP hΛ
          fun Λ' _ => hsubL Λ'
      have hwfcn : c'.WellFormed D Δ Γ Α₀ :=
        hwP.wellFormed_strict hwfc (hwfc.subtype (hHL := hHL) hD (hsubc _ subset_rfl)) hdwf
      exact ⟨c', hwfcn, hre c' hwP,
        fun a β τ_p τ_p' τ_f hraise hvτ' hvf hwfu hwfu' =>
          .arbLeafA hraise hvτ' hvf hwfu hP hrC hleaf hwP hsubL hdal hwfu' hm⟩
  | @arb Α₀ c₀ τ₀ R P₀ a₁ β₁ τ_p₁ τ_f₁ c₁ Α' u τ_p' C₀ hvR hru hL hRI hfe _ ih =>
      have hR := Value.VisibleAlong.loanSpine R hvR
      have hRf := Value.LoanSpineAlong.foldedSpine R hR
      have hwfu := Value.WellFormed.read_at_spine hru hwfc hRf
      have hwfu₀ := hwfu
      obtain ⟨hbw, hwfc₁, -⟩ := hwfu₀
      obtain ⟨-, hwp₁, hwff, hca, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
      have hwfc₁' : c₁.WellFormed D Δ Γ (Value.alphaAt Γ Α₀ c₀ R) := by
        simpa only [Value.alphaAt] using hwfc₁
      have hrc₁ : Read c₀ (R ++ [.loan]) c₁ := hru.append Read.arbLoan_m428B
      have hHL₁ : c₁.HiddenLive Γ := fun η hη => hHL η (Read.hidden_subset hrc₁ η hη)
      have hal₁ : c₁.AllValidLifetimes Γ := hal.read hrc₁
      have hanc₁ : c₁.AnchorsDead Γ := Read.anchorsDead hrc₁ (by
        simp only [List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false,
          or_self]
        exact hRf.var_bot_not_mem.2) hanc
      obtain ⟨-, hβv, -, -, hfv⟩ := hal.read hru
      obtain ⟨hcur0, hcp', hwp', hvp', hgT, hnew⟩ :=
        BC.Ty.RaiseImg_m431B.facts_m566A hD hL hwτ hvτ hgτ hwp₁ hRI hfe
      have hwT' : (BC.Ty.mutBorrow β₁ τ_f₁ τ_p').WellFormed D Δ.toBC :=
        BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcp'.symm, hwff, hwp', hβc⟩
      have hvT' : (BC.Ty.mutBorrow β₁ τ_f₁ τ_p').ValidLifetimes Γ :=
        BC.Ty.ValidLifetimes_mutBorrow.mpr
          ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hfv,
            hvp'⟩
      obtain ⟨c₁', hwfc₁n, hre₁, hch₁⟩ := ih hdis hwfc₁' hHL₁ hal₁ hanc₁ hwT' hvT' hgT
      have hraise₁ : BC.Subtype D Δ.toBC Γ (Value.alphaAt Γ Α₀ c₀ R)
          (.resBorrow a₁ τ_p₁ β₁ τ_f₁) (.resBorrow a₁ τ_p' β₁ τ_f₁) :=
        (BC.SubtypeTF.resBorrow rfl rfl .refl .refl hcur0.of_empty_alpha (.refl rfl)
          hwff).toSubtype
      have hwT'' : (BC.Ty.resBorrow a₁ τ_p' β₁ τ_f₁).WellFormed D Δ.toBC :=
        BC.Ty.WellFormed.resBorrow_iff.mpr ⟨hcp', hwp', hwff, hca, hβc⟩
      have hwfu₁' : (Value.activatedResBorrow a₁ τ_p' β₁ τ_f₁ c₁').WellFormed D Δ Γ
          (Value.alphaAt Γ Α₀ c₀ R) := ⟨hwT'', hwfc₁n, hre₁⟩
      have hch₁' := hch₁ a₁ β₁ τ_p₁ τ_p' τ_f₁ hraise₁ hvp' hfv hwfu hwfu₁'
      obtain ⟨c', hwR⟩ := read_write_exists hru (.activatedResBorrow a₁ τ_p' β₁ τ_f₁ c₁')
      have hsub : ∀ Λ, c₀.loanSet ⊆ Λ → Subtype D Δ Γ Α₀ Λ c₀ c' := fun Λ hΛ =>
        Subtype.write_spine hD R hR (fun h => absurd h Bool.false_ne_true) hwfc hru hwR hΛ
          fun Λ'' hΛ'' => hch₁'.subtype hD Λ'' ((Read.loanSet_subset hru).trans (hΛ.trans hΛ''))
      have hwfn : c'.WellFormed D Δ Γ Α₀ :=
        hwR.wellFormed_strict hwfc (hwfc.subtype (hHL := hHL) hD (hsub _ subset_rfl)) hch₁'.wf.2
      exact ⟨c', hwfn, (hL.rebuild hwR (hnew c₁')).toSubtype,
        fun a β τ_p τ_p'' τ_f hraise hvτ' _ hwfo hwfo' =>
          .arbStep hraise hvτ' hwfo hR hru hch₁' hwR hwfo'⟩

end Value.ArbNest_m566A

/-- **The fold anchor over a nested raise** (round m566A; the outer half of
    `Env.PostWalkStepRD_m385I.of_arbField_m428B`): at a current-frame binding, the fold `K` (no
    anchor) at the folded spine `Q` (header kept) holds, at the visible path `S` of its field `k`,
    the activated reserved borrow `u = ARB(a, τ_p₁, β, τ_f, c)`; the field type's lockstep reaches
    `u` at `u_F`, which raises its stored current to `τ_p'` (empty filtered index); the content
    carries the depth-n datum against the RAISED stored typing, with a discharger of its leaf
    condition; the crossings of the written path are tracked. Then a RAISE-DR step exists (`step`
    over `arbStep`* over the leaf). -/
theorem Env.PostWalkStepRD_m385I.of_foldNest_m566A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length) {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {S P : PathElems}
    {a β : Option Lifetime} {τ_p₁ τ_f : BC.Ty} {c : Value} {C : Value}
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hSv : vs[k].VisibleAlong S) (hru : Read vs[k] S (.activatedResBorrow a τ_p₁ β τ_f c))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) {F : BC.Ty}
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F)
    {Α' : BC.LftSet} {u_F τ_p' : BC.Ty}
    (hLf : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] F S Α' u_F)
    (hRI : BC.Ty.RaiseImg_m431B D Δ.toBC (Env.hctx Γ Ω) Α' a β τ_p₁ τ_f u_F τ_p')
    (hfe : BC.LftSet.filterLe (Env.hctx Γ Ω) β Α' = ∅) {Lc : BC.LftSet → BC.Ty → Prop}
    (hN : Value.ArbNest_m566A D Δ (Env.hctx Γ Ω) Lc
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S) c
      (.mutBorrow β τ_f τ_p') P C)
    {G : Prop} (hgF : G → BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) F)
    (hdis : ∀ {Α₀ : BC.LftSet} {c₀ : Value} {τ₀ : BC.Ty} {P₀ : PathElems} {Α'' : BC.LftSet}
        {u_M : BC.Ty}, c₀.WellFormed D Δ (Env.hctx Γ Ω) Α₀ → c₀.LoanSpineAlong false P₀ →
        Read c₀ P₀ C → Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) Α₀ c₀ τ₀ P₀ Α'' u_M →
        τ₀.WellFormed D Δ.toBC → τ₀.ValidLifetimes (Env.hctx Γ Ω) →
        (G → BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) τ₀) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' C.toBC u_M → Lc Α'' u_M →
        ∃ (β' : Option Lifetime) (τ'_p τ'_c : BC.Ty),
          (∀ Λ, Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) Λ C
            (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C))) ∧
          (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).WellFormed D Δ (Env.hctx Γ Ω)
            (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) ∧
          (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).AllValidLifetimes (Env.hctx Γ Ω) ∧
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
            (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).toBC u_M)
    (hX : ∀ f', Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
        (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
        (.field k :: (S ++ .loan :: P))) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hc.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hc.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hS : vs[k].LoanSpineAlong false S := Value.VisibleAlong.loanSpine S hSv
  have hSf := Value.LoanSpineAlong.foldedSpine S hS
  have hwfr := hwf.bindingsWf _ hmem
  have hwfK := Value.WellFormed.read_at_spine hrK hwfr hQ
  -- the field type: well formed, valid
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length :=
    (List.getElem?_eq_some_iff.mp hF).1
  have hFk : (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = F :=
    (List.getElem?_eq_some_iff.mp hF).2
  have hwF : F.WellFormed D Δ.toBC := by
    have hwfK₀ := hwfK
    obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
    cases hT.unique hT'
    rw [← hFk]
    exact BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have halr := hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))
  have hvF : F.ValidLifetimes (Env.hctx Γ Ω) := by
    have halK₀ := halr.read hrK
    obtain ⟨hαs, hτsv, -, -, -⟩ := halK₀
    have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt (Env.hctx Γ Ω) γ := by
      intro γ hγ
      obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
      exact (Env.hctx_live_mem_iff _ Ω η).mpr
        (.inr ((EnvRead.base (π := ⟨i, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
    rw [← hFk]
    exact BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
      (List.getElem_mem hk')
  -- the first activated reserved borrow and its content
  have hwfk := (hwfK.foldedField hk).1
  have hwfu := Value.WellFormed.read_at_spine hru hwfk hSf
  have hwfu₀ := hwfu
  obtain ⟨hbw, hwfc, -⟩ := hwfu₀
  obtain ⟨-, hwp₁, hwff, hca, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  have hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S) := by
    simpa only [Value.alphaAt] using hwfc
  have hru' : Read root (Q ++ .field k :: S) (.activatedResBorrow a τ_p₁ β τ_f c) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hru)
  have hrc : Read root ((Q ++ .field k :: S) ++ [.loan]) c := hru'.append Read.arbLoan_m428B
  have hHLc : c.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrc).hidden_subset η hη))
  have halc : c.AllValidLifetimes (Env.hctx Γ Ω) := halr.read hrc
  have hancc : c.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrc (by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false,
      false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hSf.var_bot_not_mem.2⟩)
  obtain ⟨-, hβv, -, -, hfv⟩ := halr.read hru'
  -- the raise of the first activated reserved borrow
  obtain ⟨hcur0, hcp', hwp', hvp', hgT, hnew⟩ :=
    BC.Ty.RaiseImg_m431B.facts_m566A hD hLf hwF hvF hgF hwp₁ hRI hfe
  have hwT' : (BC.Ty.mutBorrow β τ_f τ_p').WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcp'.symm, hwff, hwp', hβc⟩
  have hvT' : (BC.Ty.mutBorrow β τ_f τ_p').ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hfv, hvp'⟩
  have hraise : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S)
      (.resBorrow a τ_p₁ β τ_f) (.resBorrow a τ_p' β τ_f) :=
    (BC.SubtypeTF.resBorrow rfl rfl .refl .refl hcur0.of_empty_alpha (.refl rfl) hwff).toSubtype
  -- the chain below the fold
  obtain ⟨c', hwfcn, hre, hchain⟩ :=
    Value.ArbNest_m566A.chain hD hN hdis hcwf hHLc halc hancc hwT' hvT' hgT
  have hwT'' : (BC.Ty.resBorrow a τ_p' β τ_f).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.resBorrow_iff.mpr ⟨hcp', hwp', hwff, hca, hβc⟩
  have hch := hchain a β τ_p₁ τ_p' τ_f hraise hvp' hfv hwfu ⟨hwT'', hwfcn, hre⟩
  -- the new field and the new fold
  obtain ⟨f', hwR⟩ := read_write_exists hru (.activatedResBorrow a τ_p' β τ_f c')
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD S hS (fun h => absurd h Bool.false_ne_true) hwfk hru hwR hΛ'
      fun Λ'' hΛ'' => hch.subtype hD Λ'' ((Read.loanSet_subset hru).trans (hΛ'.trans hΛ''))
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwR.wellFormed_strict hwfk (hwfk.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hch.wf.2
  obtain ⟨-, hfield⟩ := hwfK.foldedField hk
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := vs[k].loanSet) hwfK hk
    (fun T_d' hT' hk'' => ⟨.trans (BC.Compat.symm
        (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwfk.weak hD)).2)
        (hfield T_d' hT' hk'').1, by
          cases hT.unique hT'
          rw [hFk]
          exact (hLf.rebuild hwR (hnew c')).toSubtype⟩) hwff' hsubf
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes
      (Env.hctx Γ Ω) := halr.read hrK
  exact ⟨_, Env.PostWalkStepRD_m385I.of_field_m428B hk (hX f') hget hQ hrK hwK hwfK
    hwfK' hS hru hch hwR halK.2.1 hcur⟩

/-- **The activated anchor over a nested raise** (round m566A; the outer half of
    `Env.PostWalkStepRD_m385I.of_arbNested_m428B`, AW-R at depth n): at a current-frame binding, the
    activated reserved borrow `q = ARB(a_q, τ_pq, β_q, τ_fq, c_q)` at the folded spine `Q` keeps its
    stored types; its content carries the depth-n datum against `q`'s stored typing (dead-good under
    `G`), with a discharger of its leaf condition; the crossings are tracked. Then a RAISE-DR step
    exists (`arbStep`/`arbLeaf`/`arbLeafA` at `q` with the reflexive raise). -/
theorem Env.PostWalkStepRD_m385I.of_arbAnchorNest_m566A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length) {Q : PathElems}
    {a_q β_q : Option Lifetime} {τ_pq τ_fq : BC.Ty} {c_q : Value} {P : PathElems} {C : Value}
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a_q τ_pq β_q τ_fq c_q))
    {Lc : BC.LftSet → BC.Ty → Prop}
    (hN : Value.ArbNest_m566A D Δ (Env.hctx Γ Ω) Lc (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q
      (.mutBorrow β_q τ_fq τ_pq) P C)
    {G : Prop}
    (hgq : G → BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) (.mutBorrow β_q τ_fq τ_pq))
    (hdis : ∀ {Α₀ : BC.LftSet} {c₀ : Value} {τ₀ : BC.Ty} {P₀ : PathElems} {Α'' : BC.LftSet}
        {u_M : BC.Ty}, c₀.WellFormed D Δ (Env.hctx Γ Ω) Α₀ → c₀.LoanSpineAlong false P₀ →
        Read c₀ P₀ C → Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) Α₀ c₀ τ₀ P₀ Α'' u_M →
        τ₀.WellFormed D Δ.toBC → τ₀.ValidLifetimes (Env.hctx Γ Ω) →
        (G → BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) τ₀) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' C.toBC u_M → Lc Α'' u_M →
        ∃ (β' : Option Lifetime) (τ'_p τ'_c : BC.Ty),
          (∀ Λ, Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) Λ C
            (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C))) ∧
          (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).WellFormed D Δ (Env.hctx Γ Ω)
            (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) ∧
          (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).AllValidLifetimes (Env.hctx Γ Ω) ∧
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
            (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).toBC u_M)
    (hX : ∀ c_q', Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
        (.activatedResBorrow a_q τ_pq β_q τ_fq c_q) (.activatedResBorrow a_q τ_pq β_q τ_fq c_q')
        (.loan :: P)) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hc.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hc.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfq := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfq₀ := hwfq
  obtain ⟨hbwq, hwfcq, -⟩ := hwfq₀
  obtain ⟨hcq, hwpq, hwfq', -, hβq⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbwq
  have hwTq : (BC.Ty.mutBorrow β_q τ_fq τ_pq).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcq.symm, hwfq', hwpq, hβq⟩
  have halr := hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))
  have halq := halr.read hrK
  have halq₀ := halq
  obtain ⟨-, hβqv, -, hpqv, hfqv⟩ := halq₀
  have hvTq : (BC.Ty.mutBorrow β_q τ_fq τ_pq).ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβqv, hfqv, hpqv⟩
  have hwfcq' : c_q.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfcq
  have hrcq : Read root (Q ++ [.loan]) c_q := hrK.append Read.arbLoan_m428B
  have hHLcq : c_q.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrcq).hidden_subset η hη))
  have halcq : c_q.AllValidLifetimes (Env.hctx Γ Ω) := halr.read hrcq
  have hanccq : c_q.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrcq (by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false]
    exact hQ.var_bot_not_mem.2)
  obtain ⟨c_q', hwfcn, hre, hchain⟩ :=
    Value.ArbNest_m566A.chain hD hN hdis hwfcq' hHLcq halcq hanccq hwTq hvTq hgq
  have hch := hchain a_q β_q τ_pq τ_pq τ_fq .refl hpqv hfqv hwfq ⟨hbwq, hwfcn, hre⟩
  obtain ⟨out, hwK⟩ := read_write_exists hrK (.activatedResBorrow a_q τ_pq β_q τ_fq c_q')
  exact ⟨_, i, x, root, out, Q, _, _, _, C, hX c_q', hget, hQ, hrK, hwK, hch,
    by simp [Value.toBC], rfl, hcur⟩

/-- Proof-only (round m566A): **the leaf condition of C5 at the subject `M`** (C5's leaf, m431B,
    with C5-W's, m547A): the image `u_M` of `M` at the index `Α''` is a `⊥` / Dead-Right leaf
    (`Value.ArbLeafOk_m346B`), or (under `G`, the dead-good source) a mutable-borrow type whose
    region is not hidden or hidden by the holding fold (its existentials `ηs`) with the filtered
    index at `M`'s view empty (DG-3), or a non-peelable image that is no mutable-borrow type whose
    hidden lifetimes are hidden by the holding fold (C5-W). -/
def Value.NestLeafCase_m566A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ω : Env)
    (ηs : List Lifetime) (G : Prop) (M : Value) (α : Option Lifetime) (Α'' : BC.LftSet)
    (u_M : BC.Ty) : Prop :=
  Value.ArbLeafOk_m346B D Δ.toBC Γh Α'' M u_M ∨
  (G ∧ ∃ (γ : Option Lifetime) (P C : BC.Ty), u_M = .mutBorrow γ P C ∧
    (∀ g, γ = some g → g ∈ Ω.hidden → g ∈ ηs) ∧ BC.LftSet.filterLe Γh α Α'' = ∅) ∨
  (BC.Ty.NoPeel_m431B D Δ.toBC Γh Α'' M.toBC u_M ∧
    (¬ ∃ (γ : Option Lifetime) (P C : BC.Ty), u_M = .mutBorrow γ P C) ∧
    ∀ g ∈ u_M.lifetimes, g ∈ Ω.hidden → g ∈ ηs)

/-- **The leaf discharger at a walk state** (round m566A; the leaf part of
    `Env.arbC5FoldCore_m431B`, `Env.arbC5ArbCore_m431B` and `Env.arbC5FoldCoreW_m547A`, for any
    container of `M`): `M`, a failing hidden-unprotected mutable borrow off the folds hiding its
    chain, read at the bottom-free path `W` of a binding, every hidden `g ∈ ηs` below its initial
    lifetime making `W` IFHC (`ηs`: the existentials of the holding fold, or none); at any content
    `c₀` holding `M` at a loan spine whose lockstep against a well-formed valid typing `τ₀` (dead-good
    under `G`) reaches `M` at an image satisfying the leaf condition, the Dead-Right leaf of `M`
    exists (a `⊥` image or the wrap `W`: `DMB(∅, ⊥τ_p, …)`; a Dead-Right image: the image itself)
    and the wrap's BC view is below the image. -/
theorem Env.nestLeaf_m566A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {pos : Nat} {x : String} {root : Value}
    (hb : Ω.bindings[pos]? = some (.named x, root)) {W : PathElems} {ηs : List Lifetime}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrMr : Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hbot : PathElem.bot ∉ W)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain ⟨pos, W⟩ α₀)
    (hηs : ∀ g ∈ ηs, g ∈ Ω.hidden → BC.LftLe (Env.hctx Γ Ω) (some g) (some α₀) →
      Ω.InsideFoldedHidingChain ⟨pos, W⟩ α₀)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) {G : Prop}
    {Α₀ : BC.LftSet} {c₀ : Value} {τ₀ : BC.Ty} {P₀ : PathElems} {Α'' : BC.LftSet} {u_M : BC.Ty}
    (hwfc : c₀.WellFormed D Δ (Env.hctx Γ Ω) Α₀) (hP : c₀.LoanSpineAlong false P₀)
    (hrM : Read c₀ P₀ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hLc : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) Α₀ c₀ τ₀ P₀ Α'' u_M)
    (hwτ : τ₀.WellFormed D Δ.toBC) (hvτ : τ₀.ValidLifetimes (Env.hctx Γ Ω))
    (hgτ : G → BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) τ₀)
    (hleafM : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u_M)
    (hcase : Value.NestLeafCase_m566A D Δ (Env.hctx Γ Ω) Ω ηs G (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) α
      Α'' u_M) :
    ∃ (β' : Option Lifetime) (τ'_p τ'_c : BC.Ty),
      (∀ Λ, Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) Λ
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
        (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))) ∧
      (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed
        D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) ∧
      (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
        (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).AllValidLifetimes (Env.hctx Γ Ω) ∧
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
        (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC
        u_M := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hl : Ω.lookup pos = some root := by simp [Env.lookup, hb]
  have hEM : EnvRead Ω ⟨pos, W⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrMr
  have hαh : α₀ ∈ Ω.hidden := List.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1
  have hv := Env.viewUnprot_m431B hwf hhw hEM hαh (Finset.mem_sdiff.mp hα).2
  have hwfM := Value.WellFormed.read_at_spine hrM hwfc (Value.LoanSpineAlong.foldedSpine P₀ hP)
  have hwM : (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
    have h := (hwfM.weak hD).toBCWF
    simpa only [Value.toBC] using h
  have hleaf' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' (.mutBorrow α τ_p w.toBC) u_M := by
    simpa only [Value.toBC] using hleafM
  /- a region below `M`'s view: dead, or hidden by the holding fold (then `M` is IFHC) -/
  have hanc : ∀ γ : Option Lifetime, BC.LftLe (Env.hctx Γ Ω) γ α →
      (∀ g, γ = some g → ¬ (g ∈ Ω.hidden ∧ g ∉ ηs)) → BC.LftDead (Env.hctx Γ Ω) γ := by
    intro γ hge hγ
    by_cases hγh : ∃ g, γ = some g ∧ g ∈ Ω.hidden
    · obtain ⟨g, rfl, hgh⟩ := hγh
      exfalso
      have hle : BC.LftLe (Env.hctx Γ Ω) (some g) (some α₀) :=
        .trans hge (hwf.toWellFormed.viewLe_m107B hEM)
      have hgη : g ∈ ηs := by
        by_contra hn
        exact hγ g rfl ⟨hgh, hn⟩
      exact hch (hηs g hgη hgh hle)
    · exact Env.anchorDead_m431B hhw.2.1 hv hge fun g hg hgh => hγh ⟨g, hg, hgh⟩
  /- the `⊥`-shaped wrap `DMB(∅, ⊥τ_p, …)` of `M` with its image below `u_M` -/
  have hbotW : ∀ {Αf : BC.LftSet} {insf : Bool},
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αf insf (.mutBorrow α τ_p w.toBC) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
        (Value.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC u_M →
      ∃ (β' : Option Lifetime) (τ'_p τ'_c : BC.Ty),
        (∀ Λ, Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) Λ
          (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
          (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))) ∧
        (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed
          D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) ∧
        (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).AllValidLifetimes (Env.hctx Γ Ω) ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
          (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
            (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC u_M := by
    intro Αf insf hfB hlf
    have hwfM₀ := hwfM
    obtain ⟨-, hcw, -, -, hwτp⟩ := hwfM₀
    have hcpb : BC.Compat D τ_p (.bot τ_p) := .symm (.bot rfl .refl)
    have hcomp' : BC.Compat D (.mutBorrow α τ_p w.toBC)
        (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) :=
      .mutBorrow (α := α) (β := none) rfl rfl hcpb (.symm (.bot rfl (.symm hcw)))
    have hwTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).WellFormed D Δ.toBC :=
      BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.refl, .bot rfl hwτp, .bot rfl hwτp,
        by simp [BC.LftVar.ClosedIn]⟩
    have hvTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).ValidLifetimes (Env.hctx Γ Ω) := by
      simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes, BC.LftValid, BC.LftVar.toFree?]
    have hfB' := BC.Forgettable.mutBorrow_anyIndex_m361I hD hwM hfB
      (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) false
    obtain ⟨hleaf, hdwf, hdval⟩ := Env.deadWrapLeaf_m428B hwf hhw hb hrMr hbot hwfM
      (by simpa only [Value.toBC] using hfB') (.emptyDead rfl)
      (by simpa only [Value.toBC] using hcomp') hwTb hvTb
    exact ⟨none, .bot τ_p, .bot τ_p, hleaf, hdwf, hdval, hlf⟩
  /- the Dead-Right image: the wrap's image is the target node -/
  have hdrW : ∀ {β' : Option Lifetime} {τ'_p τ'_c : BC.Ty},
      u_M = .mutBorrow β' τ'_p τ'_c → BC.LftDead (Env.hctx Γ Ω) β' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false (.mutBorrow α τ_p w.toBC) →
      BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β' τ'_p τ'_c) →
      ∃ (β' : Option Lifetime) (τ'_p τ'_c : BC.Ty),
        (∀ Λ, Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) Λ
          (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
          (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))) ∧
        (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed
          D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) ∧
        (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).AllValidLifetimes (Env.hctx Γ Ω) ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
          (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
            (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC u_M := by
    intro β' τ'_p τ'_c hu hd hfB hcomp
    subst hu
    have hfB' := BC.Forgettable.mutBorrow_anyIndex_m361I hD hwM hfB
      (Value.alphaAt (Env.hctx Γ Ω) Α₀ c₀ P₀) false
    obtain ⟨hleaf, hdwf, hdval⟩ := Env.deadWrapLeaf_m428B hwf hhw hb hrMr hbot hwfM
      (by simpa only [Value.toBC] using hfB') hd (by simpa only [Value.toBC] using hcomp)
      (hLc.wellFormed hD hwτ) (hLc.allValid hvτ)
    exact ⟨β', τ'_p, τ'_c, hleaf, hdwf, hdval, .refl (by simp [Value.toBC])⟩
  rcases hcase with hok | ⟨hG, γ, P, C, rfl, hγ, hfe⟩ | ⟨hnpM, huM, hHid⟩
  · rcases hok with ⟨τ_b, rfl⟩ | ⟨β', τ'_p, τ'_c, rfl, hd, hfB, hcomp⟩
    · /- a `⊥` image -/
      obtain ⟨hfB, hcb, hwb⟩ := BC.SubtypeTF.mutBorrow_bot_inv_m346B hleaf'
      have hwfM₀ := hwfM
      obtain ⟨-, hcw, -, -, -⟩ := hwfM₀
      have hcpb : BC.Compat D τ_p (.bot τ_p) := .symm (.bot rfl .refl)
      have hcomp' : BC.Compat D (.mutBorrow α τ_p w.toBC)
          (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) :=
        .mutBorrow (α := α) (β := none) rfl rfl hcpb (.symm (.bot rfl (.symm hcw)))
      exact hbotW hfB (by
        simp only [Value.toBC]
        exact .bot rfl rfl (.mutBorrow (β := none) rfl .refl (.bot rfl)) (.trans hcb hcomp') hwb)
    · exact hdrW rfl hd (by simpa only [Value.toBC] using hfB)
        (by simpa only [Value.toBC] using hcomp)
  · /- a congruence: DG-3 against `hnt`, or IFHC against `hch`; else Dead-Right -/
    rcases BC.SubtypeTF.mutBorrow_inv_m431B hleaf' with ⟨hge, hc, hp⟩ | ⟨hd, hf, hcomp⟩
    · exfalso
      by_cases hγh : ∃ g, γ = some g ∧ g ∈ Ω.hidden
      · obtain ⟨g, rfl, hgh⟩ := hγh
        have hle : BC.LftLe (Env.hctx Γ Ω) (some g) (some α₀) :=
          .trans hge (hwf.toWellFormed.viewLe_m107B hEM)
        exact hch (hηs g (hγ g rfl hgh) hgh hle)
      · have hγ' : ∀ g, γ = some g → g ∉ Ω.hidden := fun g hg hgh => hγh ⟨g, hg, hgh⟩
        have hdγ := Env.anchorDead_m431B hhw.2.1 hv hge hγ'
        have hcl := hLc.deadClause .nil (hgτ hG) hdγ
        rw [hfe] at hc
        exact hnt (BC.Subtype.trans (BC.Subtype.trans hc hcl) hp)
    · exact hdrW rfl hd hf hcomp
  · /- C5-W: the wrap `W` at a non-peelable non-borrow image -/
    have hnpM' : BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α'' (.mutBorrow α τ_p w.toBC) u_M := by
      simpa only [Value.toBC] using hnpM
    have hW := BC.SubtypeTF.wImage_m434B (H := fun g => g ∈ Ω.hidden ∧ g ∉ ηs) hD hwM hanc
      (BC.Ty.peelSize_m431B u_M + 1) (Nat.lt_succ_self _) .refl (hLc.wellFormed hD hwτ)
      (fun g hg hH => hH.2 (hHid g hg hH.1)) hleaf'
    obtain ⟨Αf, insf, hfB⟩ := BC.SubtypeTF.topForg_m434B hleaf' hnpM' huM
    exact hbotW hfB (by simpa only [Value.toBC] using hW)

/-- Proof-only (round m566A; m551C's C5-FAA at any depth): **the data of a RAISE-DR step at the
    stale activated reserved borrows of a failing subject `M` nested in a fold field**: the first
    activated reserved borrow `u = ARB(a, τ_p₁, β, τ_f, c)` sits at the visible path `S` of the field
    `k` of a fold `K` without anchor at the revealable `Q`; the extended lockstep of the field type
    reaches `u` at `u_F`, which raises its stored current to `τ_p'` (empty filtered index); the
    content `c` carries the depth-n datum `Value.ArbNest_m566A` against the RAISED stored typing down
    to `M` (each nested activated reserved borrow raised by its container's raised typing), with C5's
    leaf condition at `M` (DG-3 under the entry-endable root); no selected borrow is crossed between
    `K` and `M`. Depth one is C5's AR-RAISE and C5-W. -/
def Env.ArbC5NestData_m566A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω₀ Ω : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ∃ (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (_ : k < vs.length) (S P : PathElems)
    (a : Option Lifetime) (τ_p₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value)
    (T_d : BC.TypeDecl) (F : BC.Ty) (Α' : BC.LftSet) (u_F τ_p' : BC.Ty),
    Ω.bindings[π_b.pos]? = some (.named x, root) ∧
    π_b.projs = Q ++ .field k :: (S ++ .loan :: P) ∧ root.RevealableAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k].VisibleAlong S ∧
    Read vs[k] S (.activatedResBorrow a τ_p₁ β τ_f c) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
    Value.LockX_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root Q) vs[k] F S Α' u_F ∧
    BC.Ty.RaiseImg_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) Α' a β τ_p₁ τ_f u_F τ_p' ∧
    BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω) β Α' = ∅ ∧
    Value.ArbNest_m566A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω)
      (Value.NestLeafCase_m566A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω ηs
        (Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) α)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root Q) vs[k] S) c
      (.mutBorrow β τ_f τ_p') P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Value.NoHiddenCross_m431B Ω (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.field k :: (S ++ .loan :: P))

/-- **C5-FAA: the RAISE-DR step from its data** (round m566A): `of_foldNest_m566A` with the leaf
    discharger `Env.nestLeaf_m566A` (the holding fold's existentials make `M` IFHC) and the field
    type dead-good at an entry-endable root. -/
theorem Env.ArbC5NestData_m566A.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ Ω : Env} {Tr : Nat → Lifetime → Prop}
    (hinv : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot (Γ.endLifetimes Alpha) Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain π_b α₀)
    (hnt : ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ w τ_p)
    (h : Env.ArbC5NestData_m566A D Δ Γ Alpha Ω₀ Ω π_b ℓ α₀ α τ_p_0 τ_p w) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ (Γ.endLifetimes Alpha) Tr Ω Ω' := by
  obtain ⟨x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, S, P, a, τ_p₁, β, τ_f, c, T_d, F, Α',
    u_F, τ_p', hb, hπ, hQrev, hrK, hSv, hru, hT, hF, hLf, hRI, hfe, hN, hnh⟩ := h
  obtain ⟨pos, projs⟩ := π_b
  simp only at hb hπ hcur
  subst hπ
  set Γ' := Γ.endLifetimes Alpha with hΓ'
  have hwf : Env.WellFormedAndLive D Δ Γ' Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ' Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup pos = some root := by simp [Env.lookup, hb]
  have hQ := Value.RevealableAlong.foldedSpine_m140D Q hQrev
  have hSf := Value.LoanSpineAlong.foldedSpine S (Value.VisibleAlong.loanSpine S hSv)
  have hru' : Read root (Q ++ .field k :: S) (.activatedResBorrow a τ_p₁ β τ_f c) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hru)
  have hrMr : Read root (Q ++ .field k :: (S ++ .loan :: P)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have h := hru'.append (Read.cons_iff.mpr ⟨c, rfl, hN.read⟩ :
      Read (.activatedResBorrow a τ_p₁ β τ_f c) (.loan :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    simpa [List.append_assoc] using h
  have hbot : PathElem.bot ∉ Q ++ .field k :: (S ++ .loan :: P) := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hSf.var_bot_not_mem.2, hN.bot_not_mem⟩
  exact Env.PostWalkStepRD_m385I.of_foldNest_m566A hinv hb hcur hk hQ hrK hSv hru hT hF hLf hRI
    hfe hN (fun hE => Value.foldFieldDeadGood_m409B hD hQ hrK (hwf.bindingsWf _ hmem)
      (hhw.2.2.2 _ _ hmem) (Env.hiddenLive_of_lookup_hctx hl _)
      (hdg.root_m409B hwf hhw hb hcur hE) hT hF)
    (fun hwfc₀ hP₀ hrM₀ hLc₀ hwτ₀ hvτ₀ hgτ₀ hleafM₀ hcase₀ =>
      Env.nestLeaf_m566A hinv hb hrMr hbot hα hch
        (fun g hg hgh hle => Env.anchorFoldAbove_m431B (π_f := ⟨pos, Q⟩) hhw.2.1 rfl rfl
          (.base hl hrK) hg hgh (List.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1)
          (Finset.mem_sdiff.mp hα).2 hle)
        hnt hwfc₀ hP₀ hrM₀ hLc₀ hwτ₀ hvτ₀ hgτ₀ hleafM₀ hcase₀)
    (fun _ => Value.WalkCrossTracked.of_notHidden_m428B hcur hnh)

/-- Proof-only (round m566A; AW-R at any depth): **the data of a RAISE-DR step at the stale
    activated reserved borrows of a failing subject `M` nested in the content of an outer activated
    reserved borrow `q` keeping its stored types** (`Env.ArbC5ArbData_m431B` at depth n): `q` at the
    revealable `Q` of an entry-endable root (its stored typing dead-good), its content carrying the
    depth-n datum against `q`'s stored typing down to `M`, the leaf condition with no holding fold
    (`ηs = []`); no selected borrow crossed between `q` and `M`. -/
def Env.ArbC5ArbNestData_m566A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω₀ Ω : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ∃ (x : String) (root : Value) (Q : PathElems) (a_q β_q : Option Lifetime) (τ_pq τ_fq : BC.Ty)
    (c_q : Value) (P : PathElems),
    Ω.bindings[π_b.pos]? = some (.named x, root) ∧ π_b.projs = Q ++ .loan :: P ∧
    Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∧ root.RevealableAlong Q ∧
    Read root Q (.activatedResBorrow a_q τ_pq β_q τ_fq c_q) ∧
    Value.ArbNest_m566A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω)
      (Value.NestLeafCase_m566A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω []
        (Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) α)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root Q) c_q
      (.mutBorrow β_q τ_fq τ_pq) P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Value.NoHiddenCross_m431B Ω (.activatedResBorrow a_q τ_pq β_q τ_fq c_q) (.loan :: P)

/-- **AW-R at any depth: the RAISE-DR step from its data** (round m566A). -/
theorem Env.ArbC5ArbNestData_m566A.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ Ω : Env} {Tr : Nat → Lifetime → Prop}
    (hinv : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot (Γ.endLifetimes Alpha) Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain π_b α₀)
    (hnt : ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ w τ_p)
    (h : Env.ArbC5ArbNestData_m566A D Δ Γ Alpha Ω₀ Ω π_b ℓ α₀ α τ_p_0 τ_p w) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ (Γ.endLifetimes Alpha) Tr Ω Ω' := by
  obtain ⟨x, root, Q, a_q, β_q, τ_pq, τ_fq, c_q, P, hb, hπ, hE, hQrev, hrK, hN, hnh⟩ := h
  obtain ⟨pos, projs⟩ := π_b
  simp only at hb hπ hcur
  subst hπ
  set Γ' := Γ.endLifetimes Alpha with hΓ'
  have hwf : Env.WellFormedAndLive D Δ Γ' Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ' Ω := hinv.hiddenWf
  have hQ := Value.RevealableAlong.foldedSpine_m140D Q hQrev
  have hrMr : Read root (Q ++ .loan :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨c_q, rfl, hN.read⟩)
  have hbot : PathElem.bot ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hN.bot_not_mem⟩
  have hgq := hdg.arbStored_m431B hwf hhw hb hcur hE hQrev hrK
  exact Env.PostWalkStepRD_m385I.of_arbAnchorNest_m566A hinv hb hcur hQ hrK hN (fun _ => hgq)
    (fun hwfc₀ hP₀ hrM₀ hLc₀ hwτ₀ hvτ₀ hgτ₀ hleafM₀ hcase₀ =>
      Env.nestLeaf_m566A hinv hb hrMr hbot hα hch (fun g hg => absurd hg List.not_mem_nil)
        hnt hwfc₀ hP₀ hrM₀ hLc₀ hwτ₀ hvτ₀ hgτ₀ hleafM₀ hcase₀)
    (fun _ => Value.WalkCrossTracked.of_notHidden_m428B hcur hnh)

/-- Proof-only (round m566A; DR-ARB and `arbLeafA` at any depth): **the data of a RAISE-DR step at
    nested activated reserved borrows ending in a Dead-Right or a reservation leaf**, untied to a
    subject: at the current-frame binding `i`, either a fold `K` without anchor at the folded spine
    `Q` whose field type raises the first activated reserved borrow (as in `Env.ArbC5NestData_m566A`)
    or an activated reserved borrow `q` at `Q` keeping its stored types, its content (resp. the first
    borrow's) carrying the depth-n datum with no subject leaf (`Lc = False`: only `drLeaf` /
    `resLeaf` leaves), and no gate-selected mutable borrow crossed on the written path. -/
def Env.ArbNestStepData_m566A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) : Prop :=
  (∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
      (_ : k < vs.length) (S P : PathElems) (a : Option Lifetime) (τ_p₁ : BC.Ty)
      (β : Option Lifetime) (τ_f : BC.Ty) (c : Value) (T_d : BC.TypeDecl) (F : BC.Ty)
      (Α' : BC.LftSet) (u_F τ_p' : BC.Ty) (C : Value),
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    vs[k].VisibleAlong S ∧ Read vs[k] S (.activatedResBorrow a τ_p₁ β τ_f c) ∧
    D.HasTypeDecl T T_d ∧ (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
    Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] F S
      Α' u_F ∧
    BC.Ty.RaiseImg_m431B D Δ.toBC (Env.hctx Γ Ω) Α' a β τ_p₁ τ_f u_F τ_p' ∧
    BC.LftSet.filterLe (Env.hctx Γ Ω) β Α' = ∅ ∧
    Value.ArbNest_m566A D Δ (Env.hctx Γ Ω) (fun _ _ => False)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S) c
      (.mutBorrow β τ_f τ_p') P C ∧
    ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), .field k :: (S ++ .loan :: P) = P₁ ++ .deref :: P₂ →
      Read (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ Env.WalkGate D Γ Tr Ω i root Q α₀ α) ∨
  (∃ (Q : PathElems) (a_q β_q : Option Lifetime) (τ_pq τ_fq : BC.Ty) (c_q : Value)
      (P : PathElems) (C : Value),
    root.FoldedSpineAlong Q ∧ Read root Q (.activatedResBorrow a_q τ_pq β_q τ_fq c_q) ∧
    Value.ArbNest_m566A D Δ (Env.hctx Γ Ω) (fun _ _ => False)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q (.mutBorrow β_q τ_fq τ_pq) P C ∧
    ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), .loan :: P = P₁ ++ .deref :: P₂ →
      Read (.activatedResBorrow a_q τ_pq β_q τ_fq c_q) P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ Env.WalkGate D Γ Tr Ω i root Q α₀ α)

/-- **DR-ARB / `arbLeafA` at any depth: the RAISE-DR step from its data** (round m566A). -/
theorem Env.ArbNestStepData_m566A.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length) (h : Env.ArbNestStepData_m566A D Δ Γ Tr Ω i root) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' := by
  rcases h with ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, S, P, a, τ_p₁, β, τ_f, c, T_d, F, Α', u_F,
      τ_p', C, hQ, hrK, hSv, hru, hT, hF, hLf, hRI, hfe, hN, hsel⟩ |
    ⟨Q, a_q, β_q, τ_pq, τ_fq, c_q, P, C, hQ, hrK, hN, hsel⟩
  · exact Env.PostWalkStepRD_m385I.of_foldNest_m566A (G := False) hc hget hcur hk hQ hrK hSv hru
      hT hF hLf hRI hfe hN False.elim (fun _ _ _ _ _ _ _ _ hL => hL.elim)
      (fun _ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w _ hP h₁ _ hS => absurd hS (hsel P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP h₁))
  · exact Env.PostWalkStepRD_m385I.of_arbAnchorNest_m566A (G := False) hc hget hcur hQ hrK hN
      False.elim (fun _ _ _ _ _ _ _ _ hL => hL.elim)
      (fun _ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w _ hP h₁ _ hS => absurd hS (hsel P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP h₁))

end BorrowCheck.LLBCA

end
