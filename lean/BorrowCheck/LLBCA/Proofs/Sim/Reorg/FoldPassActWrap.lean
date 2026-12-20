module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveCand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepHid119
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesWire90
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynWrite367B
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitFF487

/-!
# The fold pass's activated WRAP (round m152A, plan P5 of `reports/bc3-wD-m147.md`)

The End exit's activated `⊥`-wrap (`Env.ExitWrapStepAct`) as a step of the fold's pin pass
(`Env.FoldPassMove.actWrap`), at a **candidate** of m147D / m150D (`Env.ActWrapCand_m147D` with its
side clauses `Env.ActWrapSide_m150D`): the node `n` at a loan-spine path `P` of the content `c` of an
activated reserved node `u` read along a folded spine `Q` of a named binding (any frame) is wrapped
below a `⊥`, the re-check (R) of `u` against its stored type holds, and (K) every mutable borrow
crossed by `P` keeps its typings in every killed context of `Γ^Ω`.

* `Env.SimInvariant.actWrapKept_m152A`: **the rest-state twin of the End exit's lemma**: full
  `sim_inv` across such a step (the End exit's `Env.ExitWrapStep.facts` is stated on the FKS-free
  part with the pin premises only). As the folded WRAP's `Env.SimInvariant.wrapAtDepthF_outerRt`,
  by `Env.RetargetFacts.simInvariantKept`; the outer-frame rows at the crossed positions are
  `Env.passRowsActKept_m152A` (from (K), no residue row), the stored landing clauses
  `Env.LoansLandedOuter.update_deadEnd_m98I`, F‴ₕ `Env.FksViewHidUnprot_m112D.rewrite_m119D` (the
  `⊥`-wrap rider on the folded spine `Q ++ .loan :: P`).
* `fold_pass_actWrap_m152A`: **the step of the pass** (`Env.FoldPassStep`), its kill carry by
  `Call.Env.KillCarry.of_actBotWrap_m83I` with (K) at every depth
  (`Env.ActCrossKeptT_m131A.thaw_m147D`, no field of `Env.FoldPassCrossOpen`, no row), and the
  measure: one mutable borrow fewer off a `⊥` (`Env.openMbCount`), the reserved loans with a
  current kept (`Env.RlKept`).
Proof-only; no rule, invariant conjunct or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Below the content of an activated node nothing is visible. -/
theorem Env.not_visiblePath_belowAct_m152A {Ω : Env} {i : Nat} {x : String} {root u : Value}
    {Q : PathElems} (hget : Ω.bindings[i]? = some (.named x, root)) (hrK : Read root Q u)
    (hct : u.IsContentContainer) (S : PathElems) :
    ¬ Ω.VisiblePath ⟨i, Q ++ .loan :: S⟩ := fun ⟨x', v', hv', hvis'⟩ => by
  change Ω.bindings[i]? = _ at hv'
  rw [hget] at hv'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
  have h' := ((Read.visibleAlong_append hrK _).mp hvis').2
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp h'
  rw [hct.visibleChildAt_none] at hd
  cases hd

/-- The content of an activated node after `Value.actSet`. -/
theorem Value.actSet_childAt_m152A {u c' : Value} {τ : BC.Ty} (hs : u.actStored = some τ) :
    (u.actSet c').childAt .loan = some c' := by
  cases u with
  | activatedResBorrow => rfl
  | activatedResLoan => rfl
  | _ => simp [Value.actStored] at hs

/-- `Value.actSet` gives no mutable borrow. -/
theorem Value.actSet_ne_mutBorrow_m152A {u c' : Value} {τ : BC.Ty} (hs : u.actStored = some τ)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) :
    u.actSet c' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  cases u with
  | activatedResBorrow => simp [Value.actSet]
  | activatedResLoan => simp [Value.actSet]
  | _ => simp [Value.actStored] at hs

/-- **The outer-class rows at the borrows crossed by an activated WRAP, at the owed class** (round
    m192B, ROWS-OW of `reports/bc3-wI-m187.md` cp. 6, activated container; was round m152A's
    `Env.passRowsActKept_m152A`, now its instance): (K) is asked only at the SOURCE's stored owed
    class of each crossed borrow inside the activated content (`Env.OwStored_m187I`), and each row
    gives that class at the same position from the target's gates
    (`EnvWrite.owStored_off_m192B`). Round m152A's text: the activated twin of
    `Env.passRowsCrossGood_m22`, with (K) in place of the m19 gate: a
    borrow crossed strictly above the written node is the source's at the same position (kept off
    the write path, `EnvWrite.keptFrom_off`), with a new content typed wherever the old one is in
    every killed context of `Γ^Ω`: inside the activated content by (K); above the activated node
    because its content's BC view is kept (`u` is a content container). Its rows are then the
    source's (`RetargetedBindings.outerClass_of_keptFrom1`, `Env.OuterProtForms.form_of_keptFrom`).
    Round m185B: stated for ANY written node `m` (was: the `⊥` of a WRAP); the proof reads the
    written node only through the write, so it also serves the activated W-DR's dead wrap
    (`Env.SimInvariant.actWrapDRKept_m185B`). -/
theorem Env.passRowsActOwedKept_m192B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hf : Env.RetargetFacts D Δ Γ Ω (Ω.update i out))
    (hget : Ω.bindings[i]? = some (.named x, root)) {Q P : PathElems} {u c c' n m : Value}
    {τ_s : BC.Ty} (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c) (hrc : Read c P n)
    (hwP : Write c P m c')
    (hkO : Env.CrossOwedKept_m187I D Δ (Env.hctx Γ Ω)
      (fun P₁ => Env.OwStored_m187I Γ Ω ⟨i, Q ++ .loan :: P₁⟩) c c' P) :
    Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
      Env.PassCrossedAt (Q ++ .loan :: P) q ∧ q ≠ Q ++ .loan :: P) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hrAll, hwAll, -, -, hwe⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hrev := Write.reverse_tuD hwAll hrAll
  have hew : EnvWrite Ω ⟨i, Q ++ .loan :: P⟩ m (Ω.update i out) :=
    .base hl hwAll rfl
  have hb := Env.update_sameBinder hget out
  have hctxE : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := hf.bindings.hctx_eq
  have hleE : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ (Ω.update i out)) := by
    rw [hctxE]
    exact BC.Ctx.Le.refl _
  have hlu : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hrK' : Read out Q (u.actSet c') := hwK.readback
  have hct : u.IsContentContainer := (Value.actStored_contentContainer hs c').1
  have hc' : (u.actSet c').childAt .loan = some c' := Value.actSet_childAt_m152A hs
  /- a crossed position is not strictly below the written one -/
  have hoff : ∀ q : PathElems, (Env.PassCrossedAt (Q ++ .loan :: P) q ∧ q ≠ Q ++ .loan :: P) →
      ∀ (e : PathElem) (S : PathElems),
      (⟨i, q⟩ : Path) ≠ (⟨i, Q ++ .loan :: P⟩ : Path) ++ (e :: S) := by
    intro q hC e S he
    have h₁ := congrArg Path.projs he
    change q = (Q ++ .loan :: P) ++ e :: S at h₁
    obtain ⟨⟨S', hS'⟩, -⟩ := hC
    have h₂ := congrArg List.length h₁
    have h₃ := congrArg List.length hS'
    simp only [List.length_append, List.length_cons] at h₂ h₃
    omega
  have hgate : ∀ (q : PathElems), (Env.PassCrossedAt (Q ++ .loan :: P) q ∧ q ≠ Q ++ .loan :: P) →
      ∀ (α₀ : Lifetime) (α b : Option Lifetime),
      Env.OwStored_m187I Γ (Ω.update i out) ⟨i, q⟩ α₀ α b → Env.OwStored_m187I Γ Ω ⟨i, q⟩ α₀ α b :=
    fun q hC _ _ _ => EnvWrite.owStored_off_m192B hew (hoff q hC) hf.hidden
      hf.bindings.anchors_eq hf.curLen
  /- the common part: a crossed borrow of the target, the source's at the same position, and the
     transfer of its content's typings (above the activated node in every context; inside, at the
     source's owed class) -/
  have key : ∀ (q : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      (Env.PassCrossedAt (Q ++ .loan :: P) q ∧ q ≠ Q ++ .loan :: P) →
      Read out q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ∃ w, EnvRead Ω ⟨i, q⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∀ G : BC.LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) ∨
          ∀ b : Option Lifetime, Env.OwStored_m187I Γ Ω ⟨i, q⟩ α₀ α b →
            HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p →
            HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w' τ_p) := by
    intro q ℓ α₀ α τ_p_0 τ_p w' ⟨⟨S, hS⟩, hne⟩ hrq
    have hnot : ¬ (Q ++ .loan :: P) <+: q := fun ⟨Z, hZ⟩ => hne (by
      have h1 := congrArg List.length hZ
      have h2 := congrArg List.length hS
      simp only [List.length_append] at h1 h2
      have hZ0 : Z = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hZ0
      simpa using hZ.symm)
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrq hnot
    obtain ⟨w, rfl⟩ : ∃ w, n' = .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨w', rfl⟩
      · exact Write.mutBorrow_fwd_tuD hwZ hZ
    refine ⟨w, .base hl hrn', ?_⟩
    -- inside the activated content, or above the activated node
    by_cases hin : ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .loan :: P₁
    · obtain ⟨P₁, R, hPR, hR, rfl⟩ := hin
      have hr₁ : Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp (Read.down_m18 hrK hrn')
        rw [hc] at hd
        cases hd
        exact hdr
      have hr₂ : Read c' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
        obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp (Read.down_m18 hrK' hrq)
        rw [hc'] at hd
        cases hd
        exact hdr
      obtain ⟨e, R', rfl⟩ := List.exists_cons_of_ne_nil hR
      have he : e = .deref := by
        rw [hPR] at hrc
        obtain ⟨y, hy, hyr⟩ := Read.split hrc
        cases Read.det hy hr₁
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hyr
        cases e with
        | deref => rfl
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
      subst he
      exact .inr fun b hO => hkO P₁ R' ℓ α₀ α τ_p_0 τ_p w w' hPR hr₁ hr₂ b hO
    · -- above the activated node: the content's view is kept
      refine .inl fun G hold => ?_
      have hqQ : q <+: Q := by
        obtain ⟨S', hS'⟩ : q <+: Q ++ .loan :: P := ⟨S, hS.symm⟩
        rcases List.prefix_or_prefix_of_prefix ⟨S, hS.symm⟩ (List.prefix_append Q (.loan :: P))
          with h₁ | ⟨Z, hZ⟩
        · exact h₁
        · exfalso
          cases Z with
          | nil =>
              simp only [List.append_nil] at hZ
              subst hZ
              exact Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ α τ_p_0 τ_p w' (Read.det hrK' hrq)
          | cons e Z =>
              have h₂ : Q ++ e :: Z <+: Q ++ .loan :: P := ⟨S', by rw [hZ]; exact hS'⟩
              obtain ⟨rfl, hZP⟩ :=
                List.cons_prefix_cons.mp ((List.prefix_append_right_inj Q).mp h₂)
              obtain ⟨R, hR⟩ := hZP
              refine hin ⟨Z, R, hR.symm, fun hR0 => ?_, hZ.symm⟩
              subst hR0
              simp only [List.append_nil] at hR
              subst hR
              exact hne hZ.symm
      obtain ⟨Z, rfl⟩ := hqQ
      cases Z with
      | nil =>
          rw [List.append_nil] at hrK'
          exact absurd (Read.det hrK' hrq) (Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ α τ_p_0 τ_p w')
      | cons e Z =>
      obtain ⟨n₁, out₁, hr₁, hw₁, hw₂⟩ := Write.split (π₀ := q) (π₁ := e :: Z ++ [.loan])
        (by simpa [List.append_assoc] using hwe)
      obtain rfl := Read.det hr₁ hrn'
      obtain rfl := Read.det hw₂.readback hrq
      have hrKq : Read (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: Z) u := Read.down_m18 hrn' hrK
      have hto := Write.toBC_through hw₁ hrKq hct
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at hto
      unfold HasType at hold ⊢
      rw [hto.2.2]
      exact hold
  refine ⟨?_, ?_, ?_⟩
  · intro π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv hα₀ _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨w, hrw, htr⟩ := key q ℓ α₀ α τ_p_0 τ_p w' hC hrq
    have hkept : Env.KeptFrom Ω (Ω.update p out) ⟨p, q⟩ ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
      EnvWrite.keptFrom_off hew (hoff q hC) hb hrw hnv
    have hrows := RetargetedBindings.outerClass_of_keptFrom1 (w' := w) hf.bindings hinv
      hf.curLen hout hα₀ hkept
    rw [hctxE] at hrows ⊢
    rcases htr with htr | htr
    · exact ⟨fun hfr hex => ⟨fun h' => htr _ ((hrows.1 hfr hex).1 h'),
        fun h' => htr _ ((hrows.1 hfr hex).2 h')⟩,
        fun a ha hαh hfr => htr _ (hrows.2 a ha hαh hfr)⟩
    · have hnf : ∀ hfr : α₀ ∉ Γ.frozen, α₀ ∉ Γ.frozen ∪ (Ω.update p out).hidden.toFinset :=
        fun hfr hm => (Finset.mem_union.mp hm).elim hfr hα₀
      refine ⟨fun hfr hex => ⟨fun h' => htr none (hgate q hC α₀ α none
          ⟨hnv, .inl ⟨.inr ⟨hout, hnf hfr⟩, hex, .inl ⟨rfl, h'.imp_right .inl⟩⟩⟩)
          ((hrows.1 hfr hex).1 h'),
        fun h' => htr (some α₀) (hgate q hC α₀ α (some α₀)
          ⟨hnv, .inl ⟨.inr ⟨hout, hnf hfr⟩, hex, .inr ⟨rfl, h'⟩⟩⟩)
          ((hrows.1 hfr hex).2 h')⟩,
        fun a ha hαh hfr => htr (some a) (hgate q hC α₀ α (some a)
          ⟨hnv, .inr (.inl ⟨a, ha, rfl, hout, hα₀, hαh, hfr⟩)⟩) (hrows.2 a ha hαh hfr)⟩
  · intro π' ℓ α₀ τ_p_0 τ_p w' hpi hC hout hr hnv hex hh hp hfz _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨w, hrw, htr⟩ := key q ℓ α₀ none τ_p_0 τ_p w' hC hrq
    have hkept : Env.KeptFrom Ω (Ω.update p out) ⟨p, q⟩ ⟨ℓ, α₀, none, τ_p_0, τ_p, w.toBC⟩ :=
      EnvWrite.keptFrom_off hew (hoff q hC) hb hrw hnv
    have hop : Env.OuterProtForms D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtForms
    have hform := hop.form_of_keptFrom (w' := w) (fun a ha => hf.hidden ▸ ha)
      hf.bindings.anchors_eq hleE hf.curLen hex hout hh hp hfz hkept
    rw [hctxE] at hform ⊢
    rcases htr with htr | htr
    · exact htr _ hform
    · exact htr none (hgate q hC α₀ none none
        ⟨hnv, .inr (.inr (.inr (.inr (.inl ⟨hex, hout, hh, hp, hfz, .inl ⟨rfl, rfl⟩⟩))))⟩) hform
  · /- round m200B (plan K2): the kill-step rows, at the source's owed class (its last two
       stored disjuncts are the two kill-step conjuncts, `Env.owStored_exact_m187I`) -/
    intro π' ℓ α₀ a τ_p_0 τ_p w' hpi hC hout hr hnv
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨w, hrw, htr⟩ := key q ℓ α₀ (some a) τ_p_0 τ_p w' hC hrq
    have hkept : Env.KeptFrom Ω (Ω.update p out) ⟨p, q⟩ ⟨ℓ, α₀, some a, τ_p_0, τ_p, w.toBC⟩ :=
      EnvWrite.keptFrom_off hew (hoff q hC) hb hrw hnv
    have hok : Env.OuterProtKillForms D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
    have hvk : Env.FksViewKillProt D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
    have hokH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH
    have hH : ∀ a, a ∈ (Ω.update p out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hf.hidden]
    refine ⟨fun hh hex hp hfz => ?_, fun hh hah haf => ?_, fun ha hp hfz hne => ?_⟩
    · have hform := hok.form_of_keptFrom_m193C (w' := w) hH hf.bindings.anchors_eq hleE hf.curLen
        hex hout hh hp hfz hkept
      rw [hctxE] at hform ⊢
      rcases htr with htr | htr
      · exact htr _ hform
      · exact htr (some α₀) (hgate q hC α₀ (some a) (some α₀)
          ⟨hnv, .inr (.inr (.inr (.inr (.inl ⟨hex, hout, hh, hp, hfz, .inr ⟨by simp, rfl⟩⟩))))⟩) hform
    · have hform := hvk.form_of_keptFrom_m193C (w' := w) hH hleE hf.curLen
        hout hh hah haf hkept
      rw [hctxE] at hform ⊢
      rcases htr with htr | htr
      · exact htr _ hform
      · exact htr (some a) (hgate q hC α₀ (some a) (some a)
          ⟨hnv, .inr (.inr (.inr (.inl ⟨a, rfl, rfl, hout, hh, hah, haf⟩)))⟩) hform
    · /- round m287A: P2-K-H's row, at the source's owed class (the sixth stored disjunct) -/
      have hform := hokH.form_of_keptFrom_m287A (w' := w) hH hf.bindings.anchors_eq hleE
        hf.curLen hout ha hp hfz hne hkept
      rw [hctxE] at hform ⊢
      rcases htr with htr | htr
      · exact htr _ hform
      · exact htr (some a) (hgate q hC α₀ (some a) (some a)
          ⟨hnv, .inr (.inr (.inr (.inr (.inr ⟨a, rfl, rfl, hout, ha, hp, hfz, hne⟩))))⟩) hform

/-- **The outer-class rows at the borrows crossed by an activated WRAP in the kept form** (round
    m152A; round m185B: any written node `m`): (K) in every killed context of `Γ^Ω`. Since round
    m192B the instance of `Env.passRowsActOwedKept_m192B` at the trivial class. -/
theorem Env.passRowsActKept_m152A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hf : Env.RetargetFacts D Δ Γ Ω (Ω.update i out))
    (hget : Ω.bindings[i]? = some (.named x, root)) {Q P : PathElems} {u c c' n m : Value}
    {τ_s : BC.Ty} (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c) (hrc : Read c P n)
    (hwP : Write c P m c')
    (hkT : Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P) :
    Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
      Env.PassCrossedAt (Q ++ .loan :: P) q ∧ q ≠ Q ++ .loan :: P) :=
  Env.passRowsActOwedKept_m192B hinv hf hget hrK hwK hs hc hrc hwP
    fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ b _ =>
      hkT P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ trivial b

/-- **`sim_inv` across an activated WRAP at a candidate** (round m152A: the rest-state twin of the
    End exit's `Env.ExitWrapStep.facts`, which is stated on the FKS-free part of `sim_inv` with the
    pin premises; any frame). The step is a `Reorg-Subtype` (`Env.ActWrapStep.reorg`) with
    `Env.RetargetFacts` (`outer_revealed_covered` along the wrap's walk, P37 for the crossed nodes);
    `Env.RetargetFacts.simInvariantKept` then needs: the borrows of the binding off the crossed
    positions kept (off the write path, or below the new `⊥`, where nothing is visible below an
    activated node); the outer-class rows at the crossed positions (`Env.passRowsActKept_m152A`,
    from (K); the written `⊥` is no borrow); the stored landing clauses
    (`Env.LoansLandedOuter.update_deadEnd_m98I`); F‴ₕ (`Env.FksViewHidUnprot_m112D.rewrite_m119D`
    at the folded spine `Q ++ .loan :: P` with the `⊥`-wrap rider). No residue row. -/
theorem Env.SimInvariant.actWrapKept_m152A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {u c c' : Value} {τ_s : BC.Ty} {P : PathElems} {n : Value} {τ_b : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c)
    (hcand : Env.ActWrapCand_m147D D Δ Γ Ω root Q c τ_s P n τ_b c')
    (hP37 : Ω.curFrame.bindings.length ≤ i → ∀ P' S y, P = P' ++ S → Read c P' y →
      c.ForgetFreeAlong P' → ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors := by
  have hcore := hinv.toCore
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hP, hrc, hwP, hforg, hcomp, hτb, hre, hkT⟩ := hcand
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hnwf := Value.WellFormed.read_at_spine hrc (Value.actStored_wellFormed hs hc hwfK)
    (Value.LoanSpineAlong.foldedSpine P hP)
  have hA : Env.ActWrapStep D Δ Γ i Ω (Ω.update i out) :=
    ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc, hwP,
      hnwf, hforg, hcomp, hτb, hre, rfl⟩
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    hA.reorg hwf hcore.hiddenWf hcore.borrowDepAcyclic hcore.closedCycles
  obtain ⟨hrAll, hwAll, hru, hwu, hwe⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  obtain ⟨hto', -, -⟩ := Env.exitWrap_writeAt hget hQ hrK hwK hctK hctK' (by simp) hc
    hwu (Value.actStored_write hs c') hPf hrc
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK'])
  have hleaf : Nonempty {t : Value.WalkTree n (.bot (some n) τ_b) // t.SpineGood []} :=
    ⟨⟨.wrapBot τ_b (.same _), fun P' y hcr hy => by
      cases hcr with
      | wrapBot hcr' => exact absurd hcr' (fun h => nomatch h)
      | wrapBotSelf => exact .inr ⟨[], rfl⟩⟩⟩
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hP hrc hwP
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    by_cases hcur : i < Ω.curFrame.bindings.length
    · exact hcore.outerRevealedCovered.of_outFrames_hctx
        (fun p hp => by rwa [Env.outFrames_bindings_update_of_lt Ω i out hcur] at hp)
        (fun a => by rw [hh]) hb.hctx_eq
    refine Env.OuterRevealedCovered.walk hcore.outerRevealedCovered hwf hcore.hiddenWf hl hrK
      hctK hc hwe t (fun P' y hcr hy hff a ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a)
    · exact hP37 (Nat.le_of_not_lt hcur) P' S y hS hy hff a ha'
  have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrK
    exact Write.resKept_wrap hwu hru
  have hf := Env.RetargetFacts.updateAny hcore.hiddenWf hget hb hh hto' hin' hres horc
    (fun _ => Value.AnchStep_m155I.leaf_m158I hrAll hwAll
      (fun e => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ => trivial))
  have hew : EnvWrite Ω ⟨i, Q ++ .loan :: P⟩ (.bot (some n) τ_b) (Ω.update i out) :=
    .base hl hwAll rfl
  have hr₀ : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ n := .base hl hrAll
  /- F‴ₕ: the `⊥`-wrap rider at the folded spine `Q ++ .loan :: P` (an activated node's `.loan`
     step is a folded-spine step), not visible below the activated node -/
  have hsK : u.FoldedSpineAlong (.loan :: P) := by
    cases u with
    | activatedResBorrow α τ_p β τ_f v =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hPf
    | activatedResLoan α τ_p τ_c β τ_f v =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hPf
    | _ => simp [Value.actStored] at hs
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hsK⟩
  have hnvR : ¬ root.VisibleAlong (Q ++ .loan :: P) := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hctK.visibleChildAt_none] at hd
    cases hd
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) := by
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenPinned2
    refine hsrc.rewriteNV_guard_m375B hp2 (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hget (fun a => by rw [hh]) (fun p => by rw [ha]) hsp
      (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hrAll hnvR R') hrAll hwAll
      (Value.MbFoldBack_m119D.botWrap_m119D.toLe_m121D.toK_m126D _) ?_
    intro S e T' ℓ α₀ a τ_p_0 τ_p w w' hP₁ hrS hrS' hnvS' hne hah hnp hifhc
    rcases List.append_eq_append_iff.mp hP₁ with ⟨R, hR, hR'⟩ | ⟨R, hR, hR'⟩
    · cases R with
      | nil =>
          rw [List.append_nil] at hR
          subst hR
          cases Read.det hrS hrK
          simp [Value.actStored] at hs
      | cons e₁ R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR'
          obtain ⟨rfl, hPR⟩ := hR'
          subst hR
          obtain ⟨m, hm, hmR⟩ := hrS.split
          cases Read.det hm hrK
          obtain ⟨c₁, hc₁, hR₁⟩ := Read.cons_iff.mp hmR
          rw [hc] at hc₁
          cases hc₁
          obtain ⟨m', hm', hmR'⟩ := hrS'.split
          cases Read.det hm' hwK.readback
          obtain ⟨c₁', hc₁', hR₁'⟩ := Read.cons_iff.mp hmR'
          have hcc' : (u.actSet c').childAt .loan = some c' := by
            cases u with
            | activatedResBorrow => simp [Value.actSet, Value.childAt]
            | activatedResLoan => simp [Value.actSet, Value.childAt]
            | _ => simp [Value.actStored] at hs
          rw [hcc'] at hc₁'
          cases hc₁'
          obtain ⟨x₀, hx₀, hx₀R⟩ := (hPR ▸ hrc).split
          cases Read.det hx₀ hR₁
          obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hx₀R
          cases e with
          | deref =>
              exact hkT R₁ T' ℓ α₀ (some a) τ_p_0 τ_p w w' hPR hR₁ hR₁' trivial (some a)
                (hsrc ⟨i, Q ++ .loan :: R₁⟩ ℓ α₀ a τ_p_0 τ_p w (.base hl hrS)
                  (Env.not_visiblePath_belowAct_m152A hget hrK hctK R₁) hne
                  (.inr ⟨List.mem_toFinset.mpr hah, hnp, hifhc⟩))
          | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hd
    · cases R with
      | nil =>
          rw [List.append_nil] at hR
          subst hR
          cases Read.det hrS hrK
          simp [Value.actStored] at hs
      | cons e₁ R₁ =>
          subst hR
          obtain ⟨m, hm, hmR⟩ := hrK.split
          cases Read.det hm hrS
          obtain ⟨d, hd, hR₁⟩ := Read.cons_iff.mp hmR
          cases e₁ with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              have hS_ne : ∀ (e₂ : PathElem) (S₂ : PathElems),
                  S ≠ (S ++ .deref :: R₁) ++ e₂ :: S₂ := fun e₂ S₂ hEq => by
                have := congrArg List.length hEq
                simp only [List.length_append, List.length_cons] at this
                omega
              have hnvS : ¬ Ω.VisiblePath ⟨i, S⟩ := fun hv =>
                hnvS' ((EnvWrite.visiblePath_iff (.base (π := ⟨i, S ++ .deref :: R₁⟩) hl hwK rfl)
                  ⟨i, S⟩ (fun e₂ S₂ hEq => hS_ne e₂ S₂ (congrArg Path.projs hEq))).mpr hv)
              have hty := hsrc ⟨i, S⟩ ℓ α₀ a τ_p_0 τ_p w (.base hl hrS) hnvS hne
                (.inr ⟨List.mem_toFinset.mpr hah, hnp, hifhc⟩)
              have hw_eq : w'.toBC = w.toBC := by
                rcases Write.read_cases hwK hrS' with
                  ⟨-, h⟩ | ⟨S', hS', -⟩ | ⟨S', hQ', hne', old, hold, hwo⟩
                · cases Read.det h hrS; rfl
                · exfalso
                  have := congrArg List.length hS'
                  simp only [List.length_append, List.length_cons] at this
                  omega
                · cases S' with
                  | nil => exact absurd rfl hne'
                  | cons e₂ S₂ =>
                      cases Read.det hold hrS
                      cases hwo with
                      | derefMutBorrow hv hp ho hwr =>
                          cases hv; cases ho
                          simp only [List.cons.injEq] at hp
                          obtain ⟨rfl, rfl⟩ := hp
                          have hS₂ : R₁ = S₂ := by
                            simp only [List.append_cancel_left_eq, List.cons.injEq] at hQ'
                            exact hQ'.2
                          subst hS₂
                          exact Write.toBC_congr hwr hR₁ (Value.actStored_toBC hs c')
                      | base hp _ => cases hp
                      | var | derefBox | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
                      | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan
                      | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan
                      | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all
              unfold HasType at hty ⊢
              rwa [hw_eq]
          | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hd
  refine ⟨hr, hf.simInvariantKept hinv (Env.update_rest hget out)
    (fun q => Env.PassCrossedAt (Q ++ .loan :: P) q ∨
      (false = true ∧ ∃ e S, q = (Q ++ .loan :: P) ++ e :: S))
    (Env.update_keptFrom_pass hget hwAll
      (fun q => false = true ∧ ∃ e S, q = (Q ++ .loan :: P) ++ e :: S)
      fun e S _ _ _ _ _ _ _ hrd => ?_)
    (fun _ => Env.PassRowsAt.union Env.passCrossed_split_m144A
      (Env.passRowsActKept_m152A hinv hf hget hrK hwK hs hc hrc hwP hkT)
      (Env.PassRowsAt.of_node hew.read_written fun _ _ _ _ _ _ h => by cases h))
    (hllf := fun _ => by
      simpa [Env.consAnonList] using Env.LoansLandedOuter.update_deadEnd_m98I
        (by simpa [Env.consAnonList] using hinv.loansLandedOuter) hget hwAll
        (fun e Y hs' => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs')
        (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ he => by cases he))
        (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq]))
    /- round m200B (plan K2): the promise clause across the `⊥`-wrap, no row
       `Env.SimKitOpen.subtypeRetarget` -/
    (hplf := fun _ => (hinv.outerLanding_botWrap_m193C hr₀ hew (fun a => by rw [hf.hidden])
      (fun p => by rw [hf.bindings.anchors_eq])).2)
    (hfvf := fun _ => by simpa only [Env.consAnonList_nil] using hfva)
    /- round m248B (R3 of `reports/bc3-wI-m238.md`): `outer_unexposed` across the activated
       `⊥`-wrap, a leaf write (`Env.MembersUnexposed_m210C.leaf_m248B`) -/
    (houf := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.MembersUnexposed_m210C D Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerUnexposed).leaf_m248B hget
          hrAll hwAll (fun e Y hs => by cases e <;> simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ he => by cases he) (by simp [Value.HoldsLiveRes])
          (fun p => by rw [ha]))
    /- round m354A: `outer_nf_syn` across the leaf write (`Env.OuterNFSyn_m349I.leaf_m354A`) -/
    (hnff := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.OuterNFSyn_m349I Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerNFSyn).leaf_m354A hget
        hrAll hwAll
        (fun e Y hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
        (Value.noSubjA_of_m402A rfl)
        (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [ha]))
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hh]) (fun p => by rw [ha])))
    /- round m367B: `outer_mb_syn` across the same leaf write -/
    (hmbf := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.OuterMbSyn_m353I Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerMbSyn).leaf_m367B hget
        hrAll hwAll
        (fun e Y hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
        (fun _ _ _ _ _ _ he => by cases he)
        (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [ha]))
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hh]) (fun p => by rw [ha])))
    (hpin2V := fun _ => (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
      Env.CurHiddenPinned2V Γ Ω).writeBlocker hew (fun _ => by simp [Value.PinBlocks])
      (fun _ _ _ _ _ _ he => by cases he) (fun a => by rw [hh]) (fun p => by rw [ha])),
    hto, hh, ha⟩
  obtain ⟨v, hv, hvs⟩ := EnvRead.split hrd
  obtain rfl := EnvRead.det hv hew.read_written
  obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hvs
  cases e with
  | bot =>
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      refine EnvWrite.keptFrom_insertBot hr₀ hew (Env.update_sameBinder hget out)
        (EnvRead.append hr₀ hdS) ?_
      have hn := Env.not_visiblePath_belowAct_m152A hget hrK hctK (P ++ S)
      change ¬ Ω.VisiblePath ⟨i, (Q ++ .loan :: P) ++ S⟩
      simpa only [List.append_assoc, List.cons_append] using hn
  | var | deref | loan | cycle | field _ | ifThenElse => simp [Value.childAt] at hd

/-- **The fold pass's activated WRAP** (round m152A, `Env.FoldPassMove.actWrap`): at a candidate
    (`Env.ActWrapCand_m147D` with `Env.ActWrapSide_m150D`) whose wrapped node holds a mutable borrow
    off a `⊥` (`hmb`), the activated `⊥`-wrap is a step of the pass (`Env.FoldPassStep`) removing a
    mutable borrow and keeping the reserved loans with a current, in any frame. `sim_inv` by
    `Env.SimInvariant.actWrapKept_m152A`; the visible dead pins and the caller-frame facts as the
    folded WRAP (nothing below an activated node is visible); the caller-frame carry, in an outer
    frame, by `Call.Env.KillCarry.of_actBotWrap_m83I` with (K) at every depth
    (`Env.ActCrossKeptT_m131A.thaw_m147D`: the kept form, no field of `Env.FoldPassCrossOpen`, no
    row) and the covers premise from the side clause (no live reservation strictly above `n`). -/
theorem fold_pass_actWrap_m152A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {u c c' : Value} {τ_s : BC.Ty} {P : PathElems} {n : Value} {τ_b : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hcand : Env.ActWrapCand_m147D D Δ Γ₀ Ω root Q c τ_s P n τ_b c')
    (hside : Env.ActWrapSide_m150D Γ₀ Ω i c P)
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Env.RlKept Ω Ω' := by
  have hcore := hinv.toCore
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hhw : Env.HiddenWf Γ₀ Ω := hcore.hiddenWf
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  have hA := Env.ExitWrapStepAct.of_cand_m150D hwf hhw hget hQ hrK hwK hs hc hcand hside hmb
  obtain ⟨hr, hinv', hto, hh, ha⟩ :=
    Env.SimInvariant.actWrapKept_m152A hinv hget hQ hrK hwK hs hc hcand hside.1
  obtain ⟨hP, hrc, hwP, -, -, -, -, hkT⟩ := hcand
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : u.WellFormed D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  /- the visible dead pins: nothing below the activated node is visible -/
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (u.actSet c') (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  /- the caller-frame facts: the write is below the activated node -/
  have hnvR : ¬ root.VisibleAlong (Q ++ .loan :: P) := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hctK.visibleChildAt_none] at hd
    cases hd
  have hvar : PathElem.var ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hQ.var_not_mem, by simp, hPf.var_not_mem⟩
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvR) hvar
      (fun _ _ _ h => Read.bot_var h)
  /- the carry: in the current frame the outer frames are kept; in an outer frame, the activated
     `⊥`-wrap's kill carry with (K) at every depth (kept form: no row) -/
  have hcarry : Env.FoldPassCarryOn D Δ Γ₀ A Ω (Ω.update i out) := by
    intro _ L Φ hL _ _ _
    by_cases hcur : i < Ω.curFrame.bindings.length
    · exact (Env.FoldPassCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hcur) hh
        (fun q => by rw [ha])).toX hL
    have hi : Ω.curFrame.bindings.length ≤ i := Nat.le_of_not_lt hcur
    have hcH : Env.WrapCrossHAtIn D Δ Ω c P n τ_b (Env.hctx Γ₀.thaw Ω) Γ₀.frozen := by
      intro P₁ P₂ ℓ α₀ τ_p_0 τ_p w w' hPe hr₁ hw₂ _ ht
      exact hkT.thaw_m147D hhw (fun _ _ => True) P₁ P₂ ℓ α₀ none τ_p_0 τ_p w w' hPe hr₁
        (Read.write_cross_m133A hr₁ (hPe ▸ hwP) hw₂) trivial none ht
    refine Env.FoldPassCarryX.ofKillCarry (Call.Env.KillCarry.of_actBotWrap_m83I hD hl hrK hwK
      hs hc ((Value.actStored_wellFormed hs hc hwfK).weak hD) hP hrc hwP hh ha hcH
      (fun k _ => hkT.thaw_m147D hhw (Env.TrackedAt_m133A L Φ k)) ?_)
    intro k _ P' S ℓ α₀ α τ_p v vis β₀ β τ_f τs hS hSn hy _
    have h₀ := hside.2 hi P' S _ hS hSn hy
    simp [Value.hardInitLfts] at h₀
  obtain ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, hvR⟩ := hmb
  have hb' : PathElem.bot ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.bot_not_mem', hPf.bot_not_mem'⟩
  have hvQ : root.NoVmlAlong (Q ++ .loan :: P) :=
    (Value.FoldedSpineAlong.noVml hQ).append hrK
      (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; simp [Value.actStored] at hs) hc
        (Value.FoldedSpineAlong.noVml hPf))
  exact ⟨Ω.update i out, ⟨hr, hinv', hto, hdvp', hh, fun q => by rw [ha], hfr, hcarry,
    .single_move ⟨hr, hinv', hto, hdvp', hh, fun q => by rw [ha], hfr⟩ (.actWrap hA),
    .inl fun hff => hA.ff_m487A hff (Env.hctx_congr (fun a => by rw [hh]) fun q => by rw [ha])⟩,
    Env.openMbCount_update_lt hget (Write.openMbCount_wrap_lt hwAll hrAll hb' hvQ hR hbR hvR),
    ⟨⟨i, Q ++ .loan :: P⟩, n, _, .base hl hrAll, .base hl hwAll rfl, .inl ⟨τ_b, rfl⟩⟩⟩

end BorrowCheck.LLBCA

end
