module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsTouch
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapStep

@[expose] public section

/-!
# The caller carry of the End exit's field WRAP (R-EXITWRAP, field arm)

Round 37, `reports/bc3-inv-exitouter.md` (fixes F-N and item 3). The field arm of
`Env.ExitWrapStep` wraps a node at a structural path `P` of a folded value's field and records
that no mutable borrow is crossed strictly above the wrapped node (F-N). In an outer frame the
caller carry (`Call.Env.KillCarry`) is then proved: the kill-steps by the uncrossable twins
(their crossing premises are vacuous), the covers by the structural-path copies below of the
box/borrow-path lemmas of `Call/Frame/OuterWrap.lean`, the frozen hidden lifetimes by
`Call.Env.FrzCarry.walk` and the outer forms by `Call.Env.OuterFormsCarry.outerWrapAt_oft` (its
crossing fact is vacuous as well). Proof-only.
-/

namespace BorrowCheck.LLBCA

namespace Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ_b : BC.Ty}

/-- `Write.boxBorrow_hardInitLfts` along a structural path (constructed ADT fields included):
    strictly above the written node the write rewrites boxes, tuples, mutable borrows and ADT
    values, none with a hard initial lifetime. -/
theorem Write.structAlong_hardInitLfts_ewc {x u nv : Value} :
    ∀ {T : PathElems}, T ≠ [] → x.StructAlong T → Write x T nv u → u.hardInitLfts = ∅
  | [], hT, _, _ => absurd rfl hT
  | _ :: _, _, hP, hw => by
      cases hw with
      | base hp _ => cases hp
      | derefBox _ _ hout _ =>
          subst hout
          rfl
      | derefMutBorrow _ _ hout _ =>
          subst hout
          rfl
      | fieldTuple _ _ _ hout _ =>
          subst hout
          rfl
      | fieldAdt _ _ _ hout _ =>
          subst hout
          rfl
      | var | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan
      | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | ifThenElse =>
          simp_all [Value.StructAlong]


/-- `Value.forgettable_branch` along a structural path: below a forgettable value, a path `T'`
    leaving the written path `P` passes through a node, strictly below the root, that the write
    keeps and whose BC view is forgettable (`BC.Forgettable.descend`, through `.cons` at a
    constructed ADT). No crossing fact is used. -/
theorem Value.forgettable_branch_ewc {G : BC.LftCtx} (hD : D.WellFormed) :
    ∀ (P : PathElems) {v v' nv u : Value} {T' : PathElems} {Α : BC.LftSet} {inside : Bool},
      v.StructAlong P → v.WeakWellFormed D Δ → Write v P nv v' → Read v T' u →
      ¬ P <+: T' → ¬ T' <+: P → BC.Forgettable D Δ.toBC G Α inside v.toBC →
      ∃ R w, R ≠ [] ∧ R <+: T' ∧ Read v R w ∧ Read v' R w ∧
        ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w.toBC
  | [], _, _, _, _, _, _, _, _, _, _, _, hPT, _, _ => absurd (List.nil_prefix) hPT
  | _ :: _, _, _, _, _, [], _, _, _, _, _, _, _, hTP, _ => absurd (List.nil_prefix) hTP
  | e :: P, v, v', nv, u, e' :: T₀, Α, inside, hP, hwf, hw, hu, hPT, hTP, hf => by
      obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hu
      have hwfB := hwf.toBCWF
      cases hw with
      | base hp _ => cases hp
      | derefBox hv hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases e' with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD (.box .nil) hwfB hf
              obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ := Value.forgettable_branch_ewc hD P hP hwf hw'
                hcT
                (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
              exact ⟨.deref :: R, w, List.cons_ne_nil _ _, List.cons_prefix_cons.mpr ⟨rfl, hRT⟩,
                Read.cons_iff.mpr ⟨_, rfl, hr⟩, Read.cons_iff.mpr ⟨_, rfl, hr'⟩, hcov⟩
          | _ => simp [Value.childAt] at hc
      | derefMutBorrow hv hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases e' with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD (.mutBorrow .nil) hwfB hf
              obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ :=
                Value.forgettable_branch_ewc hD P hP hwf.2.1 hw' hcT (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
              exact ⟨.deref :: R, w, List.cons_ne_nil _ _, List.cons_prefix_cons.mpr ⟨rfl, hRT⟩,
                Read.cons_iff.mpr ⟨_, rfl, hr⟩, Read.cons_iff.mpr ⟨_, rfl, hr'⟩, hcov⟩
          | _ => simp [Value.childAt] at hc
      | fieldTuple hv hget hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨he, rfl⟩ := hp
          obtain ⟨i, rfl⟩ : ∃ i, e = .field i := ⟨_, he⟩
          injection he with he
          subst he
          obtain ⟨x, hx, hPx⟩ := hP
          obtain rfl : x = _ := Option.some.inj (hx.symm.trans hget)
          cases e' with
          | field j' =>
              simp only [Value.childAt] at hc
              have hwfc : Value.WeakWellFormed D Δ c := Values.WeakWellFormed.get hwf hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD
                (.tuple (List.mem_map.mpr ⟨c, List.mem_of_getElem? hc, rfl⟩) .nil) hwfB hf
              by_cases hj : j' = i
              · subst hj
                obtain rfl : c = _ := Option.some.inj (hc.symm.trans hget)
                obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ :=
                  Value.forgettable_branch_ewc hD P hPx hwfc hw' hcT (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                  (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
                refine ⟨.field j' :: R, w, List.cons_ne_nil _ _,
                  List.cons_prefix_cons.mpr ⟨rfl, hRT⟩, Read.cons_iff.mpr ⟨_, hc, hr⟩,
                  Read.cons_iff.mpr ⟨_, ?_, hr'⟩, hcov⟩
                simp only [Value.childAt]
                exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
              · refine ⟨[.field j'], c, List.cons_ne_nil _ _,
                  List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
                  Read.cons_iff.mpr ⟨_, hc, .base rfl rfl⟩,
                  Read.cons_iff.mpr ⟨_, ?_, .base rfl rfl⟩, Α₁, in₁, hf₁⟩
                simp only [Value.childAt]
                rw [List.getElem?_set_ne (Ne.symm hj)]
                exact hc
          | _ => simp [Value.childAt] at hc
      | @fieldAdt _ _ _ _ _ T n cons αs? τs υs ηs ζ φ f _ _ hv hget hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases cons with
          | false => simp [Value.StructAlong] at hP
          | true =>
          obtain ⟨x, hx, hPx⟩ := hP
          obtain rfl : x = _ := Option.some.inj (hx.symm.trans hget)
          cases e' with
          | field j' =>
              simp only [Value.childAt] at hc
              have hwfc : Value.WeakWellFormed D Δ c := Values.WeakWellFormed.get hwf.2.1 hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD
                (.cons (List.mem_map.mpr ⟨c, List.mem_of_getElem? hc, rfl⟩) .nil) hwfB hf
              by_cases hj : j' = f
              · subst hj
                obtain rfl : c = _ := Option.some.inj (hc.symm.trans hget)
                obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ := Value.forgettable_branch_ewc hD _ hPx
                  hwfc hw' hcT (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                  (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
                refine ⟨.field j' :: R, w, List.cons_ne_nil _ _,
                  List.cons_prefix_cons.mpr ⟨rfl, hRT⟩, Read.cons_iff.mpr ⟨_, hc, hr⟩,
                  Read.cons_iff.mpr ⟨_, ?_, hr'⟩, hcov⟩
                simp only [Value.childAt]
                exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
              · refine ⟨[.field j'], c, List.cons_ne_nil _ _,
                  List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
                  Read.cons_iff.mpr ⟨_, hc, .base rfl rfl⟩,
                  Read.cons_iff.mpr ⟨_, ?_, .base rfl rfl⟩, Α₁, in₁, hf₁⟩
                simp only [Value.childAt]
                rw [List.getElem?_set_ne (Ne.symm hj)]
                exact hc
          | _ => simp [Value.childAt] at hc
      | var | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
      | deadMutBorrow | deadShrBorrow
      | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | ifThenElse =>
          simp_all [Value.StructAlong]


/-- `Value.wrapAt_trackedNodes` along a structural path: a tracked node of the wrapped field is a
    node of the source off the wrapped path, and each forgettable ancestor-or-self of it has a
    forgettable counterpart in the target (`Value.forgettable_branch_ewc`). -/
theorem Value.wrapAt_trackedNodes_ewc {G : BC.LftCtx} {F : Finset Lifetime} {f c f' : Value}
    {P : PathElems} (hD : D.WellFormed) (hwfv : f.WeakWellFormed D Δ) (hP : f.StructAlong P)
    (hrc : Read f P c) (hwP : Write f P (.bot (some c) τ_b) f') :
    ∀ {T' : PathElems} {u : Value}, Read f' T' u → f'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read f T' u ∧ f.ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read f R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁ <+: R₁' ∧ R₁' <+: T' ∧ Read f' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC := by
  intro T' u hu hff hob _
  have hkk : ∀ e c', (Value.bot (some c) τ_b).childAt e = some c' → e = .bot ∧ c' = c := by
    intro e c' he
    cases e with
    | bot =>
        simp only [Value.childAt, Option.some.injEq] at he
        exact ⟨rfl, he.symm⟩
    | _ => simp [Value.childAt] at he
  rcases Write.read_back_insert hwP hkk hrc hu with ⟨rfl, rfl⟩ | ⟨T, rfl, -⟩ |
    ⟨hPT, x, hx, hxu⟩
  · obtain ⟨a, ha, -⟩ := hob
    simp [Value.hardInitLfts] at ha
  · exfalso
    have hb := Value.forgetFreeAlong_append_read hff hwP.readback
    simp [Value.ForgetFreeAlong, Value.forgetSourceAt] at hb
  · rcases hxu with rfl | ⟨T, hT, hPe, hwx⟩
    · /- `T'` leaves `P`: a strict prefix of `P` reads a box, a tuple or a mutable borrow, with no
         hard initial lifetime -/
      have hTP : ¬ T' <+: P := by
        rintro ⟨S, hS⟩
        cases S with
        | nil => exact hPT ⟨[], by simpa using hS.symm⟩
        | cons e S =>
            subst hS
            obtain ⟨a, ha, -⟩ := hob
            have hnil : ∀ y : Value, y.StructAlong (e :: S) → y.hardInitLfts = ∅ := by
              intro y hbb
              cases y with
              | box => rfl
              | mutBorrow => rfl
              | tuple => rfl
              | adt => rfl
              | _ => simp [Value.StructAlong] at hbb
            rw [hnil _ (Value.StructAlong.split_fw hP hx).2] at ha
            simp at ha
      refine ⟨hx, Write.forgetFreeAlong_back_above hwP (fun e S h' => hPT ⟨e :: S, h'.symm⟩)
        hff, ?_⟩
      intro R₁ w Α inside hR hw₁ hf
      by_cases hRP : R₁ <+: P
      · obtain ⟨Pr, rfl⟩ := hRP
        obtain ⟨Tr, rfl⟩ := hR
        obtain ⟨w₀, w₀', hw₀, hwT, hwR⟩ := Write.split hwP
        obtain rfl := Read.det hw₀ hw₁
        obtain ⟨m, hm, hmT⟩ := Read.split hx
        obtain rfl := Read.det hm hw₁
        obtain ⟨R, w', -, hRT, -, hr', hcov⟩ := Value.forgettable_branch_ewc hD Pr
          (Value.StructAlong.split_fw hP hw₁).2 (hwfv.read hw₁) hwT hmT
          (fun h' => hPT ((List.prefix_append_right_inj R₁).mpr h'))
          (fun h' => hTP ((List.prefix_append_right_inj R₁).mpr h')) hf
        exact ⟨R₁ ++ R, w', List.prefix_append _ _, (List.prefix_append_right_inj R₁).mpr hRT,
          hwR.readback.append hr', hcov⟩
      · have hPR : ¬ P <+: R₁ := fun h' => hPT (h'.trans hR)
        exact ⟨R₁, w, List.prefix_refl _, hR, (Write.read_disjoint_value hwP ⟨hPR, hRP⟩).mpr hw₁,
          Α, inside, hf⟩
    · exfalso
      obtain ⟨a, ha, -⟩ := hob
      have hP' := hP
      rw [hPe] at hP'
      rw [Write.structAlong_hardInitLfts_ewc hT (Value.StructAlong.split_fw hP' hx).2 hwx] at ha
      simp at ha


/-- `Env.RevealCarry.outerWrapAt` along a structural path (round 37, item 3 of
    `reports/bc3-inv-exitouter.md`): the covers of the tracked nodes are kept across an outer
    ⊥-wrap at depth. -/
theorem Env.RevealCarry.outerWrapAt_ewc {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} (hD : D.WellFormed)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].StructAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw (by rw [hW]; exact BC.Ctx.Le.refl _)
    fun _ _ _ _ _ _ hr' hw' hp => Env.RevealPayload.envWrite hr' hw'
      fun _ _ hl hrd hwr => hp.fieldRewrite hk hl hrd hwr
        (Value.wrapAt_trackedNodes_ewc hD hwfv hP hrc hwP)

/-- **R-EXITWRAP, field arm** (round 37, `reports/bc3-inv-exitouter.md` F-N): the field WRAP of
    the End exit carries the caller kill-steps, for every tracked family. No mutable borrow is
    crossed strictly above the wrapped node, so the crossing premises of the uncrossable twins
    (`hunc`, `hunc'`) and the crossing fact of the outer forms (`Env.WrapCrossHAt`) are vacuous;
    the covers by `Env.RevealCarry.outerWrapAt_ewc` (the wrapped path is structural). -/
theorem _root_.BorrowCheck.LLBCA.Env.ExitWrapStepField.killCarry {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapStepField D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime) (Ξ : BC.LftCtx) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  obtain ⟨-, -, -, -, -, hh, ha, -⟩ := Env.ExitWrapStep.facts hinv hpre (.inr (.inl h))
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
    hrK, hwK, hwfK, hP, hrc, hwP, -, -, -, -, -, -, -, -, hnc, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have hwfv : vs[k].WeakWellFormed D Δ :=
    Values.WeakWellFormed.get (hwfK.weak hD).2.1 (List.getElem?_eq_getElem hk)
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update i out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun p => by rw [ha])
  exact Env.KillCarry.ofOld
    ⟨Env.KillStepsCarry.outerWrapAt_unc hk hrE hwE hrc hwP (hctx Ξ).symm
        fun _ _ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe hr _ _ => hnc P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe hr,
      Env.RevealCarry.outerWrapAt_ewc hD hk hrE hwE hwfv hP hrc hwP (hctx Ξ.thaw),
      Env.FrzCarry.walk hrE (by simp [Value.IsContentContainer]) hwE
        (fun p hp => by rw [ha]; exact hp),
      .ofReal (Env.KillStepsCarryV.outerWrapAt_unc hk hrE hwE hrc hwP (hctx Ξ.thaw)
        fun _ _ P₁ P₂ ℓ α₀ a τ_p_0 τ_p w hPe hr _ _ _ =>
          hnc P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w hPe hr),
      Env.AnchCarryP_m155I.of_envWrite_m167B hrE hwE
        (fun _ _ _ _ hrd hwr => Value.AnchRootStep_m167B.fold hrd hwr)
        (fun p hp => by rw [ha]; exact hp)⟩
    (Env.OuterFormsCarry.outerWrapAt_oft hk hrE hwE hrc hwP hh ha
      fun P₁ P₂ ℓ α₀ τ_p_0 τ_p w _ hPe hr _ _ => (hnc P₁ P₂ ℓ α₀ none τ_p_0 τ_p w hPe hr).elim)

/-- **The current-frame crossing arm of the field WRAP carries the caller kill-steps** (round
    m247A, CUR-4): the step writes in the current frame, so the outer frames are unchanged
    (`Env.outFrames_update_of_lt`) and `Env.KillCarry.of_outFrames_eq` gives the carry (the step keeps
    the hidden lifetimes and the anchor pairs), for every family. -/
theorem _root_.BorrowCheck.LLBCA.Env.ExitWrapStepFieldC_m230I.killCarry_m247A {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapStepFieldC_m230I D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime) (Ξ : BC.LftCtx) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  obtain ⟨-, -, -, -, -, hh, ha, -⟩ := Env.ExitWrapStep.facts hinv hpre (.inr (.inr h))
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', -, hcur, -, -,
    -, -, -, -, -, -, rfl⟩ := h
  exact Env.KillCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hcur))
    (fun a ha' => by rw [hh] at ha'; exact ha') (fun q hq => by rw [ha]; exact hq)
/-- **The outer activated WRAP keeps the outer forms** (round 37, `reports/bc3-inv-exitouter.md`
    F-H; the activated twin of `Env.OuterFormsCarry.outerWrapAt_oft`): the WRAP inserts
    `⊥(some n, τ_b)` over `n` at `Q ++ .loan :: P` below the activated node `u` at `Q`
    (`Env.ActWrapStep.readWrite`). A subject below the new `⊥` is the source's one `⊥` shallower
    (`EnvWrite.insertBot_back`); a subject off the wrapped path is the source's; a subject crossed
    by the WRAP below the activated node is retyped by the crossing fact `hcrossH`; one crossed
    above it keeps its BC content, the activated node's view being independent of its child. -/
theorem Env.OuterFormsCarry.outerActWrap_oft {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω : Env} {p : Nat} {root out u c c' n : Value} {Q P : PathElems} {τ_s : BC.Ty}
    (hl : Ω.lookup p = some root) (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c) (hrc : Read c P n)
    (hwP : Write c P (.bot (some n) τ_b) c')
    (hh : (Ω.update p out).hidden = Ω.hidden) (ha : (Ω.update p out).anchors = Ω.anchors)
    {F₀ : Finset Lifetime}
    (hcrossH : LLBCA.Env.WrapCrossHAtIn D Δ Ω c P n τ_b (Env.hctx Ξ.thaw Ω) F₀) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ (Ω.update p out) := by
  have hctx : Env.hctx Ξ.thaw (Ω.update p out) = Env.hctx Ξ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  obtain ⟨hrAll, hwAll, -, hwu, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hrW : EnvRead Ω ⟨p, Q ++ .loan :: P⟩ n := .base hl hrAll
  have hwW : EnvWrite Ω ⟨p, Q ++ .loan :: P⟩ (.bot (some n) τ_b) (Ω.update p out) :=
    .base hl hwAll rfl
  have hrE : EnvRead Ω ⟨p, Q⟩ u := .base hl hrK
  have hbc : ∀ (G : BC.LftCtx) (Α : BC.LftSet),
      BC.Subtype D Δ.toBC G Α (u.actSet c').toBC u.toBC := fun G Α => by
    have he : (u.actSet c').toBC = u.toBC := by
      cases u with
      | activatedResBorrow => simp only [Value.actSet, Value.toBC]
      | activatedResLoan => simp only [Value.actSet, Value.toBC]
      | _ => simp [Value.actStored] at hs
    rw [he]
    exact BC.Subtype.refl' _
  have hch : ∀ β, Env.chain Ω β = Env.chain (Ω.update p out) β :=
    Env.chain_congr_perm (fun x => by rw [hh]) (fun q => by rw [ha])
  have hchain : ∀ {q q' : Path} {α₀ : Lifetime},
      (∀ β, Ω.InsideFoldedHiding q β → (Ω.update p out).InsideFoldedHiding q' β) →
      Ω.InsideFoldedHidingChain q α₀ → (Ω.update p out).InsideFoldedHidingChain q' α₀ :=
    fun hT hi => Env.InsideFoldedHidingChain.transport (fun η hη => hch _ ▸ hη) hT hi
  intro k' F _ hf
  rw [hctx]
  have hreach : Ω.reach F ⊆ (Ω.update p out).reach F :=
    Env.reach_mono_of_anchors subset_rfl fun q hq => by rw [ha]; exact hq
  intro q ℓ α₀ τ_p_0 τ_p w hd hq hex hhid
  have hd₀ : k' + 1 ≤ Ω.frameDepth q.pos := by rwa [hwW.frameDepth_oe2] at hd
  have hhid₀ : α₀ ∈ Ω.hidden := by rwa [hh] at hhid
  rcases EnvWrite.insertBot_back hrW hwW hq with ⟨T', rfl, hx₀, hIFH, -⟩ |
    ⟨hne, w₀, hx₀, hcase⟩
  · exact (hf ((⟨p, Q ++ .loan :: P⟩ : Path) ++ T') ℓ α₀ τ_p_0 τ_p w hd₀ hx₀
      (fun hi => hex (hchain hIFH hi)) hhid₀).imp_right
      fun hz => Finset.union_subset_union subset_rfl hreach hz
  have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
    hex (hchain (fun β => (hwW.insideFoldedHiding_iff q hne).mpr) hi)
  refine (hf q ℓ α₀ τ_p_0 τ_p w₀ hd₀ hx₀ hex₀ hhid₀).imp (fun ht => ?_)
    fun hz => Finset.union_subset_union subset_rfl hreach hz
  rcases hcase with rfl | ⟨P₂, hπ, hwr⟩
  · exact ht
  obtain ⟨qp, qP⟩ := q
  have hπP : Q ++ .loan :: P = qP ++ .deref :: P₂ := congrArg Path.projs hπ
  have hpos : p = qp := congrArg Path.pos hπ
  subst hpos
  rcases List.append_eq_append_iff.mp hπP with ⟨a', rfl, hfa⟩ | ⟨c'', rfl, hdc⟩
  · cases a' with
    | nil => simp at hfa
    | cons e₁ P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hfa
        obtain ⟨rfl, hP⟩ := hfa
        obtain ⟨K', hK', hKr⟩ := EnvRead.split (π₀ := Q) (π₁ := .loan :: P₁) hx₀
        obtain rfl := EnvRead.det hK' hrE
        obtain ⟨u', hu', huP⟩ := Read.cons_iff.mp hKr
        rw [hc, Option.some.injEq] at hu'
        subst hu'
        exact hcrossH.hidden P₁ P₂ ℓ α₀ τ_p_0 τ_p w₀ w hP huP hwr hhid₀ ht
  · cases c'' with
    | nil => simp at hdc
    | cons e₁ R =>
        simp only [List.cons_append, List.cons.injEq] at hdc
        obtain ⟨rfl, rfl⟩ := hdc
        obtain ⟨m, hm, hmR⟩ := EnvRead.split (π₀ := qP) (π₁ := .deref :: R) hrE
        obtain rfl := EnvRead.det hm hx₀
        obtain ⟨u₁, hu₁, huR⟩ := Read.cons_iff.mp hmR
        simp only [Value.childAt, Option.some.injEq] at hu₁
        subst hu₁
        obtain ⟨v₁, v₁', hv₁, hw₁, hw₂⟩ := Write.split hwr
        obtain rfl := Read.det hv₁ huR
        obtain rfl := Write.det hw₁ hwu
        have hsub := Write.subtype_back_le hw₂ huR (hbc (Env.hctx Ξ.thaw Ω))
        unfold HasType at ht ⊢
        exact (hsub ∅).trans ht

end Call

end BorrowCheck.LLBCA

end
