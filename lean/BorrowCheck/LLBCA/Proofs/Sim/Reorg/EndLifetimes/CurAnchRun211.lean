module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CurAnchRunNodes211
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CurAnchStepF
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchPeelExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace

/-!
# Step F of plan 7c′: the current frame's anchor form along the End run (round m211B)

The field `run` of the step-F residue: from the third `…IfHard` premise at the End's entry to part
`mb` of the current frame's anchor form at the post-phase walk's start. Carried along the run, on
the peeled named roots of the current frame: m149A's per-root form `Value.AnchOK_m149A`
(`Env.CurAnchOK_m211B`) against `G = live(kill(Γ, Α)) ∪ prot(kill(Γ, Α), Ω)`, with the node
invariant `RunRes_m211B` (`CurAnchRunNodes211.lean`). Each rule is m167B's
(`DirectReorgEnd.anchOKFromP_m167B`), except where a visible write of a node with a visible child
or an activated reserved loan happens: for a current-frame root `vis_dead_m149A` is false, and
the write goes through `Value.AnchOK_m149A.write_newVis_m211B` (the written value has no visible
activated reserved loan), discharged by N2 (`CovResLive_m207B.arl_m211B`) against the
well-formedness of the step's target (`Env.ArlDeadIn_m211B`).

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### A write of a value with no visible activated reserved loan -/

/-- **`Value.AnchOK_m149A.write_new` with a visible written position allowed** when the written
    value has no activated reserved loan at a visible path (then no configuration passes through
    the written position at or above its anchor). -/
theorem Value.AnchOK_m149A.write_newVis_m211B {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {root out old nt : Value} {W : PathElems}
    (h : root.AnchOK_m149A G H) (hr : Read root W old) (hw : Write root W nt out)
    (hVis : root.VisibleAlong W → ∀ U a τ_p₁ τ_c₁ β τ_f c, nt.VisibleAlong U →
      Read nt U (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c) → False)
    (hDir : ∀ Q, W = Q ++ [.loan] → root.AnchorAt_m149A Q old → old.DirectOK_m149A G →
      nt.DirectOK_m149A G ∧ ∀ γ v, nt ≠ .fakeMutLoan γ v)
    (hStr : ∀ Q γ v₀ R', W = Q ++ .loan :: .loan :: R' →
      root.AnchorAt_m149A Q (.fakeMutLoan γ v₀) → v₀.StructAlong R' → Read v₀ R' old →
      ¬ old.BareWriteSite_m147D →
      ¬ nt.BareWriteSite_m147D ∧ (∀ e P, ¬ nt.StructAlong (e :: P)) ∧
        ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    out.AnchOK_m149A G H := by
  /- a configuration never passes through `W` at or above its anchor -/
  have hnotAbove : ∀ {Q c}, out.AnchorAt_m149A Q c → ∃ c₀, root.AnchorAt_m149A Q c₀ ∧
      (((∀ X U, Q ++ X ≠ W ++ U) ∧ c₀ = c) ∨ ∃ Z, W = Q ++ .loan :: Z ∧ Write c₀ Z nt c) := by
    intro Q c hA
    rcases Value.anchorAt_back_m149A hw hA with
      ⟨U, -, hvW, hvU, a, τ_p₁, τ_c₁, β, τ_f, hrU⟩ | hok
    · exact (hVis hvW U a τ_p₁ τ_c₁ β τ_f c hvU hrU).elim
    · exact hok
  /- the structural configurations, read back -/
  have key : ∀ {Q γ v R n}, out.AnchorAt_m149A Q (.fakeMutLoan γ v) → v.StructAlong R →
      Read v R n → (∃ γ₀ v₀ n₀, root.AnchorAt_m149A Q (.fakeMutLoan γ₀ v₀) ∧ v₀.StructAlong R ∧
        Read v₀ R n₀ ∧ (∀ U, Q ++ .loan :: .loan :: R ≠ W ++ U) ∧
        (n₀ = n ∨ ∃ e Z, Write n₀ (e :: Z) nt n)) ∨
      (¬ n.BareWriteSite_m147D ∧ ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    intro Q γ v R n hA hR hn
    obtain ⟨c₀, hA₀, hrel⟩ := hnotAbove hA
    rcases hrel with ⟨hne, rfl⟩ | ⟨Z, hWZ, hwc⟩
    · exact .inl ⟨γ, v, n, hA₀, hR, hn, fun U => hne _ U, .inl rfl⟩
    · cases Z with
      | nil =>
          exfalso
          have hnt := Write.nil_inv_m149A hwc
          have hold : c₀ = old := Read.det hA₀.read_loan (hWZ ▸ hr)
          subst hold
          exact (hDir Q hWZ hA₀ (h.direct Q _ hA₀)).2 γ v hnt.symm
      | cons e Z =>
          obtain ⟨v₀, rfl, hwv, rfl⟩ := Write.cons_inv_fakeMutLoan_m146D hwc
          have hrv : Read v₀ Z old := hA₀.read_inner (by rw [← hWZ]; exact hr)
          by_cases hZR : ∃ U, R = Z ++ U
          · obtain ⟨U, rfl⟩ := hZR
            obtain ⟨hRZ, hRU⟩ := (Value.structAlong_append_m149A hwv.readback).mp hR
            have hRZ₀ : v₀.StructAlong Z := Value.structAlong_back_m149A hwv hRZ fun e S he => by
              have := congrArg List.length he
              simp at this
            obtain ⟨hnb, hns, hnm⟩ := hStr Q γ v₀ Z hWZ hA₀ hRZ₀ hrv
              (h.clean Q γ v₀ Z old hA₀ hRZ₀ hrv)
            cases U with
            | nil =>
                rw [List.append_nil] at hn
                obtain rfl := Read.det hn hwv.readback
                exact .inr ⟨hnb, hnm⟩
            | cons e U => exact absurd hRU (hns e U)
          · have hS : ∀ T, R ≠ Z ++ T := fun T hT => hZR ⟨T, hT⟩
            obtain ⟨r, hrR, hrel'⟩ := Write.read_back_nonext hwv hrv hS hn
            refine .inl ⟨γ, v₀, r, hA₀,
              Value.StructAlong.of_visibleAlong_m146D
                ((Write.visibleAlong_nonext hwv hS).mp (Value.StructAlong.visibleAlong_m146D hR))
                (Value.StructAlong.edges_m146D hR), hrR, fun U hU => ?_, ?_⟩
            · rw [hWZ] at hU
              simp only [List.append_assoc, List.cons_append] at hU
              exact hS U (List.cons.inj (List.cons.inj (List.append_cancel_left hU)).2).2
            · rcases hrel' with rfl | ⟨T, hT, hwT, -⟩
              · exact .inl rfl
              · cases T with
                | nil => exact absurd (by simpa using hT.symm) (hS [])
                | cons e' T => exact .inr ⟨e', T, hwT⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Q c hA
    obtain ⟨c₀, hA₀, hrel⟩ := hnotAbove hA
    have hd := h.direct Q c₀ hA₀
    rcases hrel with ⟨-, rfl⟩ | ⟨Z, hWZ, hwc⟩
    · exact hd
    · cases Z with
      | nil =>
          have hnt := Write.nil_inv_m149A hwc
          have hold : c₀ = old := Read.det hA₀.read_loan (hWZ ▸ hr)
          subst hold hnt
          exact (hDir Q hWZ hA₀ hd).1
      | cons e Z => exact Write.directOK_of_cons_m149A hwc G hd
  · intro Q γ v R n hA hR hn hb
    obtain ⟨γ₀, v₀, n₀, hA₀, hR₀, hn₀, -, hrel⟩ | ⟨hnb, -⟩ := key hA hR hn
    swap
    · exact hnb hb
    have hc := h.clean Q γ₀ v₀ R n₀ hA₀ hR₀ hn₀
    rcases hrel with rfl | ⟨e, Z, hwn⟩
    · exact hc hb
    · exact hc (Write.bare_of_cons_m149A hwn hb)
  · intro Q γ v R ℓ α₀ α τ_p_0 τ_p w hA hR hn hpin
    obtain ⟨γ₀, v₀, n₀, hA₀, hR₀, hn₀, hne, hrel⟩ | ⟨-, hnm⟩ := key hA hR hn
    swap
    · exact absurd rfl (hnm ℓ α₀ α τ_p_0 τ_p w)
    have hpin₀ := Value.pinnable_back_nonext_m149A hw (hA.read_end hn) hne hpin
    rcases hrel with rfl | ⟨e, Z, hwn⟩
    · exact h.mb Q γ₀ v₀ R ℓ α₀ α τ_p_0 τ_p w hA₀ hR₀ hn₀ hpin₀
    · obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwn
      exact h.mb Q γ₀ v₀ R ℓ α₀ α τ_p_0 τ_p w₀ hA₀ hR₀ hn₀ hpin₀

/-- **The peeled adapter of `Value.AnchOK_m149A.write_newVis_m211B`** (twin of
    `Value.AnchOK_m149A.write_newP_m160A`): the side conditions on the unpeeled nodes; a visible
    activated reserved loan of the peeled written node is one of the written node. -/
theorem Value.AnchOK_m149A.write_newVisP_m211B {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {root out old nt : Value} {W : PathElems}
    (h : root.peelW_m155I.AnchOK_m149A G H) (hr : Read root W old) (hw : Write root W nt out)
    (hVis : root.VisibleAlong W → ∀ U a τ_p₁ τ_c₁ β τ_f c, nt.VisibleAlong U →
      Read nt U (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c) → False)
    (hDir : old.DirectOK_m149A G →
      nt.DirectOK_m149A G ∧ (∀ γ v, nt ≠ .fakeMutLoan γ v) ∧ nt.NotWrap_m160A)
    (hStr : ¬ old.BareWriteSite_m147D → nt.SafeEnd_m149A ∧ nt.NotWrap_m160A) :
    out.peelW_m155I.AnchOK_m149A G H := by
  obtain ⟨W', hw', hr', hv'⟩ := hw.peelW_m158I
  refine h.write_newVis_m211B (hr' old hr) hw'
    (fun hvis U a τ_p₁ τ_c₁ β τ_f c hvU hrU => ?_)
    (fun _ _ _ hdo => ?_) (fun _ _ _ _ _ _ _ _ hnb => ?_)
  · obtain ⟨U₀, x, hrx, hvx, hpx, h1, h2⟩ := Read.peelW_back_vis_m160A hrU hvU
    obtain ⟨c₀, rfl, -⟩ := (Value.peelW_inv_m160A h1 h2).left a τ_p₁ τ_c₁ β τ_f c hpx
    exact hVis (hv' hvis) U₀ a τ_p₁ τ_c₁ β τ_f c₀ hvx hrx
  · obtain ⟨hd, hf, hsl, hite⟩ := hDir (Value.anchChildOk_of_peelW_m155I hdo)
    obtain ⟨-, hf', -, hdir'⟩ := Value.head_peelW_m160A hsl hite
    exact ⟨hdir' _ hd, hf' hf⟩
  · obtain ⟨⟨hb, hs, hm⟩, hnw⟩ := hStr (fun hob => hnb (Value.bare_of_peelW_m160A hob))
    obtain ⟨-, -, hm', -⟩ := Value.head_peelW_m160A hnw.left hnw.right
    exact ⟨fun hb' => hb (Value.bare_peelW_back_m160A hnw hb'),
      fun e P hsP => hs e [] (Value.structAlong_peelW_head_m160A hnw hsP), hm' hm⟩

/-! ### On the current frame's named roots -/

/-- Proof-only (round m211B): m149A's per-root form on the peel of every named binding of the
    current frame. -/
def Env.CurAnchOK_m211B (G : Finset Lifetime) (H : Lifetime → Lifetime → Prop) (Ω : Env) :
    Prop :=
  ∀ i x root, i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    root.peelW_m155I.AnchOK_m149A G H

/-- **One write keeps the current frame's form** when it keeps it on the written root (twin of
    `Env.AnchOKFromP_m167B.envWrite`; the premise also reads the new root in the target). -/
theorem Env.CurAnchOK_m211B.envWrite {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop}
    {Ω Ω' : Env} {π : Path} {old nt : Value}
    (h : Env.CurAnchOK_m211B G H Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω')
    (hval : ∀ x root out, π.pos < Ω.curFrame.bindings.length →
      Ω.bindings[π.pos]? = some (.named x, root) → Read root π.projs old →
      Write root π.projs nt out → (∀ U v, Read out U v → EnvRead Ω' ⟨π.pos, U⟩ v) →
      root.peelW_m155I.AnchOK_m149A G H → out.peelW_m155I.AnchOK_m149A G H) :
    Env.CurAnchOK_m211B G H Ω' := by
  cases hw with
  | @base root root' hlook hwr hΩ =>
  subst hΩ
  obtain ⟨hlook', hrd⟩ := hr
  have hroot0 := Option.some.inj (hlook.symm.trans hlook')
  subst hroot0
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
  change root₀ = root at hroot
  subst root₀
  have hlen := Env.curFrame_bindings_length_update Ω π.pos root'
  have hbind := Env.bindings_update Ω π.pos root' hget
  have hπlt : π.pos < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hΩ' : ∀ U v, Read root' U v → EnvRead (Ω.update π.pos root') ⟨π.pos, U⟩ v :=
    fun _ _ hU => .base (Env.lookup_update_self hlook) hU
  intro i x v hi hgi
  rw [hlen] at hi
  rw [hbind] at hgi
  by_cases hiπ : i = π.pos
  · subst hiπ
    rw [List.getElem?_set_self hπlt] at hgi
    simp only [Option.some.injEq, Prod.mk.injEq] at hgi
    obtain ⟨rfl, rfl⟩ := hgi
    exact hval x root _ hi hget hrd hwr hΩ' (h _ x root hi hget)
  · rw [List.getElem?_set_ne (Ne.symm hiπ)] at hgi
    exact h i x v hi hgi

/-- The current frame's form across `Env.CyclicSetsEq`. -/
theorem Env.CurAnchOK_m211B.of_cyclicSetsEq {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env} (h : Env.CurAnchOK_m211B G H Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.CurAnchOK_m211B G H Ω' := by
  have hlen : ∀ Ω₀ : Env,
      Ω₀.eraseCyclicSets.curFrame.bindings.length = Ω₀.curFrame.bindings.length := by
    intro Ω₀
    rw [Env.eraseCyclicSets_curFrame, Env.eraseCyclicSets_bindings, List.length_map]
  have hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    rw [← hlen Ω, heq, hlen Ω']
  intro i x root' hi hget'
  rw [hcur] at hi
  have hb := congrArg (fun Ω₀ : Env => Ω₀.bindings[i]?) heq
  simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, hget', Option.map_some] at hb
  obtain ⟨⟨b, root⟩, hget, hbr⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at hbr
  obtain ⟨rfl, hre⟩ := hbr
  refine (h i x root hi hget).of_eraseCyclicSets ?_
  rw [← Value.peelW_eraseCyclicSets_m160A, ← Value.peelW_eraseCyclicSets_m160A, hre]

/-- **`Env.EndLifetimes` keeps the current frame's form** (twin of
    `Env.AnchOKAllP_m160A.endLifetimes`). -/
theorem Env.CurAnchOK_m211B.endLifetimes {D : BC.DeclCtx} {Γ : BC.LftCtx} {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env} (h : Env.CurAnchOK_m211B G H Ω)
    (hend : Env.EndLifetimes D Γ Ω Ω') : Env.CurAnchOK_m211B G H Ω' := by
  intro i x root' hi hget'
  have hi' : i < Ω.curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_of_frames hend.left]
    exact hi
  have hr := List.Forall₂.getElem?_rel hend.right i
  rw [hget'] at hr
  revert hr
  generalize hg : Ω.bindings[i]? = a
  intro hr
  cases hr with
  | @some p p' hp =>
      obtain ⟨b, root⟩ := p
      obtain ⟨hb, hv⟩ := hp
      simp only at hb hv
      subst hb
      exact (h i x root hi' hg).endLifetimes hv.peelW_m160A

/-! ### The activated reserved loans of a step's target -/

/-- Proof-only (round m211B): every activated reserved loan of `Ω` has a reservation lifetime
    outside `L` (well-formedness, read in a context whose live lifetimes contain `L`). -/
def Env.ArlDeadIn_m211B (L : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (c : Value) (a' : Lifetime), EnvRead Ω π (.activatedResLoan a τ_p τ_c β τ_f c) →
    a = some a' → a' ∉ L

/-- A well-formed environment has its activated reserved loans dead in its `hctx`. -/
theorem Env.WellFormed.arlDeadIn_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) {L : Finset Lifetime}
    (hL : ∀ a ∈ L, a ∈ (Env.hctx Γ Ω).live) : Env.ArlDeadIn_m211B L Ω := by
  intro π a τ_p τ_c β τ_f c a' hr ha ha'
  obtain ⟨Α, hv⟩ := hwf.readValue_hctx hr
  simp only [Value.WellFormed] at hv
  subst ha
  exact LftDead.not_mem_live hv.1 (hL a' ha')

/-- Two paths below disjoint paths are disjoint. -/
theorem Path.Disjoint.append_right_m211B {p q : Path} (h : Path.Disjoint p q) (U : PathElems) :
    Path.Disjoint p ⟨q.pos, q.projs ++ U⟩ := by
  refine ⟨fun ⟨hpos, hpre⟩ => ?_, fun ⟨hpos, hpre⟩ => ?_⟩
  · rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append q.projs U) with h1 | h1
    · exact h.1 ⟨hpos, h1⟩
    · exact h.2 ⟨hpos.symm, h1⟩
  · exact h.2 ⟨hpos, (List.prefix_append q.projs U).trans hpre⟩

/-! ### The rules -/

/-- The fake-loan wrapper of a mutable loan has no visible activated reserved loan. -/
theorem Value.noArl_ite_leaf_m211B {c : Bool} {α : Option Lifetime} {m : Value}
    (hleaf : ∀ e, m.visibleChildAt e = none)
    (hm : ∀ a τ_p₁ τ_c₁ β τ_f c', m ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c') {U : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c' : Value}
    (hv : (if c then Value.fakeMutLoan α m else m).VisibleAlong U)
    (hr : Read (if c then Value.fakeMutLoan α m else m) U (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c')) :
    False := by
  rcases Value.read_ite_fakeMutLoan_leaf hleaf hv hr with he | he
  · cases he
  · exact hm a τ_p₁ τ_c₁ β τ_f c' he.symm

/-- A leaf has no visible activated reserved loan, unless it is one. -/
theorem Value.noArl_leaf_m211B {m : Value} (hleaf : ∀ e, m.visibleChildAt e = none)
    (hm : ∀ a τ_p₁ τ_c₁ β τ_f c', m ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c') {U : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c' : Value}
    (hv : m.VisibleAlong U) (hr : Read m U (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c')) : False :=
  hm a τ_p₁ τ_c₁ β τ_f c' (Value.read_of_leaf hleaf hv hr).symm

/-- A mutable borrow whose current value has a `CovResLive_m207B` BC view has no visible
    activated reserved loan of reservation lifetime outside `L`. -/
theorem CovResLive_m207B.arl_mutBorrow_m211B {D : BC.DeclCtx} {L : Finset Lifetime} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (h : CovResLive_m207B D L v.toBC) {U : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hv : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).VisibleAlong U)
    (hr : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) U (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) :
    ∃ a', a = some a' ∧ a' ∈ L := by
  refine CovResLive_m207B.arl_m211B (D := D) ?_ hv hr
  simp only [Value.toBC]
  exact CovResLive_m207B.mutBorrow_of h

set_option maxHeartbeats 1600000 in
/-- **One runtime step of `Reorg-EndLifetimes` keeps m149A's per-root form on the peeled named
    roots of the current frame** (twin of `DirectReorgEnd.anchOKFromP_m167B`), given the run's node
    invariant at the source (`hN`) and the deadness of the activated reserved loans of the target
    (`hT`): a visible give-back writes a value with no visible activated reserved loan (N2), and a
    visible reserved loan with a dying initial lifetime is not activated (its view is live). -/
theorem DirectReorgEnd.curAnchOK_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env}
    (h : DirectReorgEnd D Δ Ξ Ω Ω') (hG : ∀ a ∈ G, BC.LftLive Ξ a)
    (hN : Env.NodesOK (RunRes_m211B D Ξ.live) Ω) (hT : Env.ArlDeadIn_m211B Ξ.live Ω')
    (hA : Env.CurAnchOK_m211B G H Ω) : Env.CurAnchOK_m211B G H Ω' := by
  cases h with
  | deadMutBorrow hr hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | pinnedMutBorrowReset hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | deadShrBorrow hr hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | shrBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | shrBorrowKill hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | shrLoan hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_peelEqP_m160A hrd hwr
        (by simp only [Value.peelW_m155I])
  | mutBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_sameP_m160A hrd hwr (by
        simp only [Value.peelW_m155I]
        exact ⟨(fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun e _ hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => exact hs),
          (fun _ _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
          (fun _ _ _ _ _ _ he => by
            cases he
            exact ⟨_, _, _, rfl⟩),
          fun hb => hb, fun _ hd => hd, fun _ hp => hp⟩)
  | @mutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f v_src Ω₁ Α_l
      P_src hb hl hdisj hd hα hw₁ hsrc hout hseq hw₂ =>
      have hA₁ := hA.envWrite hb hw₁ fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hl) hw₂
        fun x _ _ hi hget hrd hwr hΩ' hok => hok.write_newVisP_m211B hrd hwr
          (fun hvis U a τ_p₁ τ_c₁ β τ_f' c hvU hrU => by
            have hvπ : Ω.VisiblePath π_l :=
              hw₁.visiblePath_back_disjoint hdisj ⟨x, _, hget, hvis⟩
            have hpos : π_l.pos < Ω.curFrame.bindings.length := by
              rw [← hw₁.curFrame_length]
              exact hi
            have hn := (hN π_l _ hpos hvπ hl).1 (LftDead.not_mem_live hd)
            have hcov : CovResLive_m207B D Ξ.live
                (if vis_l then Value.fakeMutLoan α'_l v_f else v_f).toBC := by
              refine CovResLive_m207B.ite_fakeMutLoan ?_
              rw [subtypedValSequence.toBC_latest hseq]
              exact hn
            obtain ⟨a', rfl, ha'⟩ := hcov.arl_m211B hvU hrU
            exact hT _ _ _ _ _ _ _ a' (hΩ' _ _ (hwr.readback.append hrU)) rfl ha')
          (fun hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
          (fun hnb => by
            cases vis_l with
            | false => exact absurd (Value.bare_mutLoan_m149A.mpr rfl) hnb
            | true => exact ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩)
  | @virtualMutLoan π_l π_src α₀ α α' v v_f v_src τ_f τs Α_l P_src hl hd hα hsrc hout hseq hw =>
      exact hA.envWrite hl hw fun x _ _ hi hget hrd hwr hΩ' hok => hok.write_newVisP_m211B hrd hwr
        (fun hvis U a τ_p₁ τ_c₁ β τ_f' c hvU hrU => by
          have hn := (hN π_l _ hi ⟨x, _, hget, hvis⟩ hl).1 (LftDead.not_mem_live hd)
          have hcov : CovResLive_m207B D Ξ.live (Value.fakeMutLoan α' v_f).toBC := by
            simp only [Value.toBC]
            refine CovResLive_m207B.mutLoan_of ?_
            rw [subtypedValSequence.toBC_latest hseq]
            exact hn
          obtain ⟨a', rfl, ha'⟩ := hcov.arl_m211B hvU hrU
          exact hT _ _ _ _ _ _ _ a' (hΩ' _ _ (hwr.readback.append hrU)) rfl ha')
        (fun hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
        (fun _ => ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩)
  | fakeMutLoan hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_sameP_m160A hrd hwr (by
        simp only [Value.peelW_m155I]
        exact ⟨(fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun _ _ hs => by simp [Value.StructAlong] at hs),
          (fun _ _ _ _ _ _ he => by cases he),
          (fun _ _ he => by
            cases he
            exact ⟨_, rfl⟩),
          (fun _ _ _ _ _ _ he => by cases he), fun hb => hb, fun _ hd => hd, fun _ hp => hp⟩)
  | cyclicMutBorrowKeep hr hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | cyclicMutLoan hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun hdo => hdo)
        (fun hnb hb => hnb (Value.bare_cyclicMutLoan_m149A.mpr
          (Value.bare_cyclicMutLoan_m149A.mp hb)))
  | mutBorrowCyclic hb hl hd hα hwv hw =>
      exact hA.envWrite hb hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src
      Ω₁ Α_l P_src hb hl hdisj hd hα hw₁ hsrc hout hseq hw₂ =>
      have hA₁ := hA.envWrite hb hw₁ fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hl) hw₂
        fun x _ _ hi hget hrd hwr hΩ' hok => hok.write_newVisP_m211B hrd hwr
          (fun hvis U a τ_p₁ τ_c₁ β' τ_f' c hvU hrU => by
            have hvπ : Ω.VisiblePath π_l :=
              hw₁.visiblePath_back_disjoint hdisj ⟨x, _, hget, hvis⟩
            have hpos : π_l.pos < Ω.curFrame.bindings.length := by
              rw [← hw₁.curFrame_length]
              exact hi
            have hn := (hN π_l _ hpos hvπ hl).1 (LftDead.not_mem_live hd)
            have hcov : CovResLive_m207B D Ξ.live
                (if vis_l then Value.fakeMutLoan α'_l v_f else v_f).toBC := by
              refine CovResLive_m207B.ite_fakeMutLoan ?_
              rw [subtypedValSequence.toBC_latest hseq]
              exact hn
            obtain ⟨a', rfl, ha'⟩ := hcov.arl_m211B hvU hrU
            exact hT _ _ _ _ _ _ _ a' (hΩ' _ _ (hwr.readback.append hrU)) rfl ha')
          (fun hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
          (fun hnb => by
            cases vis_l with
            | false => exact absurd (Value.bare_mutLoan_m149A.mpr rfl) hnb
            | true => exact ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩)
  | pinnedMutBorrowCyclic hb hl hd hα hwv hw =>
      exact hA.envWrite hb hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₁ hsrc hout hseq hw₂ =>
      have hA₁ := hA.envWrite hb hw₁ fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hl) hw₂
        fun x _ _ hi hget hrd hwr hΩ' hok => hok.write_newVisP_m211B hrd hwr
          (fun hvis U a τ_p₁ τ_c₁ β' τ_f' c hvU hrU => by
            have hvπ : Ω.VisiblePath π_l :=
              hw₁.visiblePath_back_disjoint hdisj ⟨x, _, hget, hvis⟩
            have hpos : π_l.pos < Ω.curFrame.bindings.length := by
              rw [← hw₁.curFrame_length]
              exact hi
            have hn := (hN π_l _ hpos hvπ hl).2
            have hcov : CovResLive_m207B D Ξ.live
                (if vis_l then Value.fakeMutLoan α_l v_f else v_f).toBC := by
              refine CovResLive_m207B.ite_fakeMutLoan ?_
              rw [subtypedValSequence.toBC_latest hseq]
              exact hn
            obtain ⟨a', rfl, ha'⟩ := hcov.arl_m211B hvU hrU
            exact hT _ _ _ _ _ _ _ a' (hΩ' _ _ (hwr.readback.append hrU)) rfl ha')
          (fun hdo => False.elim hdo)
          (fun hnb => by
            cases vis_l with
            | false => exact absurd (Value.bare_cyclicMutLoan_m149A.mpr rfl) hnb
            | true => exact ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩)
  | resBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial)
        (fun hnb hb => hnb (Value.bare_resBorrow_m149A.mpr (Value.bare_resBorrow_m149A.mp hb)))
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hd hdisj hsrc hout hseq hvb hvb' hβ hvis hvl hvl' hvl'' hw₁ hw₂ =>
      subst hvb hvb' hβ hvis hvl hvl' hvl''
      have hdisj' : Path.Disjoint π_b π_l := ⟨hdisj.2, hdisj.1⟩
      have hA₁ := hA.envWrite hl hw₁ fun x _ _ hi hget hrd hwr hΩ₁ hok => hok.write_newVisP_m211B
        hrd hwr
        (fun hvis U a τ_p₁ τ_c₁ β τ_f' c hvU hrU => by
          cases res_l with
          | true =>
              have hn := (hN π_l _ hi ⟨x, _, hget, hvis⟩ hl).1.1 rfl (LftDead.not_mem_live hd)
              obtain ⟨a', rfl, ha'⟩ := hn
              simp only [↓reduceIte] at hwr
              exact hT _ _ _ _ _ _ _ a'
                ((hw₂.read_disjoint hdisj').mpr (hΩ₁ _ _ hwr.readback)) rfl ha'
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hvU hrU
              exact Value.noArl_ite_leaf_m211B (fun _ => by simp [Value.visibleChildAt])
                (fun _ _ _ _ _ _ he => by cases he) hvU hrU)
        (fun hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
        (fun hnb => by
          cases vis with
          | false => exact absurd (Value.bare_resLoan_m149A.mpr rfl) hnb
          | true =>
              cases res_l with
              | true =>
                  exact ⟨Value.safeEnd_arl_m149A _ _ _ _ _ _, Value.NotWrap_m160A.arl _ _ _ _ _ _⟩
              | false =>
                  cases β_l with
                  | none => exact ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩
                  | some β =>
                      exact ⟨Value.safeEnd_mutLoan_m149A _ _ _ _ _,
                        Value.NotWrap_m160A.mutLoan _ _ _ _ _ _⟩)
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hb) hw₂
        fun x _ _ hi hget hrd hwr hΩ' hok => hok.write_newVisP_m211B hrd hwr
          (fun hvis U a τ_p₁ τ_c₁ β τ_f' c hvU hrU => by
            cases res_b with
            | true =>
                simp only [↓reduceIte] at hvU hrU
                exact Value.noArl_leaf_m211B (fun _ => by simp [Value.visibleChildAt])
                  (fun _ _ _ _ _ _ he => by cases he) hvU hrU
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hvU hrU hwr
                have hvπ : Ω.VisiblePath π_b :=
                  hw₁.visiblePath_back_disjoint hdisj ⟨x, _, hget, hvis⟩
                have hpos : π_b.pos < Ω.curFrame.bindings.length := by
                  rw [← hw₁.curFrame_length]
                  exact hi
                have hn := (hN π_b _ hpos hvπ hb).1 (LftDead.not_mem_live hd)
                rw [← subtypedValSequence.toBC_latest hseq] at hn
                obtain ⟨a', rfl, ha'⟩ := hn.arl_mutBorrow_m211B hvU hrU
                exact hT _ _ _ _ _ _ _ a' (hΩ' _ _ (hwr.readback.append hrU)) rfl ha')
          (fun _ => by
            cases res_b with
            | true =>
                exact ⟨trivial, (fun _ _ he => by cases he), Value.NotWrap_m160A.arb _ _ _ _ _⟩
            | false =>
                exact ⟨trivial, (fun _ _ he => by cases he),
                  (fun _ _ _ _ he => by cases he), fun _ _ _ _ _ he => by cases he⟩)
          (fun hnb => by
            cases res_b with
            | false => exact absurd (Value.bare_resBorrow_m149A.mpr rfl) hnb
            | true =>
                exact ⟨Value.safeEnd_arb_m149A _ _ _ _ _, Value.NotWrap_m160A.arb _ _ _ _ _⟩)
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl hrv hd hvb hvb' hwv hβ hvis hvl hvl' hvl'' hw =>
      subst hvb hvb' hβ hvis hvl hvl' hvl''
      exact hA.envWrite hl hw fun x _ _ hi hget hrd hwr hΩ' hok => hok.write_newVisP_m211B hrd hwr
        (fun hvis U a τ_p₁ τ_c₁ β τ_f' c hvU hrU => by
          cases res_l with
          | true =>
              have hn := (hN π_l _ hi ⟨x, _, hget, hvis⟩ hl).1.1 rfl (LftDead.not_mem_live hd)
              obtain ⟨a', rfl, ha'⟩ := hn
              simp only [↓reduceIte] at hwr
              exact hT _ _ _ _ _ _ _ a' (hΩ' _ _ hwr.readback) rfl ha'
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hvU hrU
              exact Value.noArl_ite_leaf_m211B (fun _ => by simp [Value.visibleChildAt])
                (fun _ _ _ _ _ _ he => by cases he) hvU hrU)
        (fun hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
        (fun hnb => by
          cases vis with
          | false => exact absurd (Value.bare_resLoan_m149A.mpr rfl) hnb
          | true =>
              cases res_l with
              | true =>
                  exact ⟨Value.safeEnd_arl_m149A _ _ _ _ _ _, Value.NotWrap_m160A.arl _ _ _ _ _ _⟩
              | false =>
                  cases β_l with
                  | none => exact ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩
                  | some β =>
                      exact ⟨Value.safeEnd_cyclicResLoan_m149A _ _ _ _ _ _ _,
                        Value.NotWrap_m160A.cyclicResLoan _ _ _ _ _ _ _ _⟩)
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj hsrc hout hseq hw₁ hw₂ =>
      have hA₁ := hA.envWrite hl hw₁ fun _ _ _ _ _ hrd hwr _ hok => hok.write_newVisP_m211B hrd hwr
        (fun _ _ _ _ _ _ _ _ hvU hrU => Value.noArl_leaf_m211B
          (fun e => by simp [Value.visibleChildAt]) (fun _ _ _ _ _ _ he => by cases he) hvU hrU)
        (fun hdo => ⟨hdo, (fun _ _ he => by cases he), Value.NotWrap_m160A.mutLoan _ _ _ _ _ _⟩)
        (fun hnb => by
          cases vis with
          | false => exact absurd (Value.bare_cyclicResLoan_m149A.mpr rfl) hnb
          | true =>
              exact ⟨Value.safeEnd_mutLoan_m149A _ _ _ _ _,
                Value.NotWrap_m160A.mutLoan _ _ _ _ _ _⟩)
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hb) hw₂
        fun x _ _ hi hget hrd hwr hΩ' hok => hok.write_newVisP_m211B hrd hwr
          (fun hvis U a τ_p₁ τ_c₁ β' τ_f' c hvU hrU => by
            have hvπ : Ω.VisiblePath π_b :=
              hw₁.visiblePath_back_disjoint hdisj ⟨x, _, hget, hvis⟩
            have hpos : π_b.pos < Ω.curFrame.bindings.length := by
              rw [← hw₁.curFrame_length]
              exact hi
            have hn : CovResLive_m207B D Ξ.live (latestFuture τ_p τs') := (hN π_b _ hpos hvπ hb).2
            rw [← subtypedValSequence.toBC_latest hseq] at hn
            obtain ⟨a', rfl, ha'⟩ := hn.arl_mutBorrow_m211B hvU hrU
            exact hT _ _ _ _ _ _ _ a' (hΩ' _ _ (hwr.readback.append hrU)) rfl ha')
          (fun _ => ⟨trivial, (fun _ _ he => by cases he),
            (fun _ _ _ _ he => by cases he), fun _ _ _ _ _ he => by cases he⟩)
          (fun hnb => absurd trivial hnb)
  | @cyclicResBorrowMutReturn π_l π_src Pi_b vis ℓ Α_c β₀ β_l β_b β'_l τ_f τ_b_0 τ_b τ_p τs τs'
      v_c v'_c v_p v_f v'_f v_src P_src Α_l hl hrv hd hwv hseq₁ hsrc hout hseq₂ hβ hv hw =>
      subst hv
      exact hA.envWrite hl hw fun x _ _ hi hget hrd hwr hΩ' hok => hok.write_newVisP_m211B hrd hwr
        (fun hvis U a τ_p₁ τ_c₁ β τ_f' c hvU hrU => by
          have hn := (hN π_l _ hi ⟨x, _, hget, hvis⟩ hl).1 (LftDead.not_mem_live hd)
          have hcov : CovResLive_m207B D Ξ.live
              (if vis then Value.fakeMutLoan β'_l v_f else v_f).toBC := by
            refine CovResLive_m207B.ite_fakeMutLoan ?_
            rw [subtypedValSequence.toBC_latest hseq₂]
            exact hn
          obtain ⟨a', rfl, ha'⟩ := hcov.arl_m211B hvU hrU
          exact hT _ _ _ _ _ _ _ a' (hΩ' _ _ (hwr.readback.append hrU)) rfl ha')
        (fun hdo => (dead_not_mem_m149A hG (α := β₀) hdo hd).elim)
        (fun hnb => by
          cases vis with
          | false => exact absurd (Value.bare_cyclicResLoan_m149A.mpr rfl) hnb
          | true => exact ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩)
  | cyclicResBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial)
        (fun hnb => absurd trivial hnb)
  | activatedResBorrow hr hα hβ hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_sameP_m160A hrd hwr (by
        simp only [Value.peelW_m155I]
        exact ⟨(fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun e => by
            cases res with
            | true =>
                cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
            | false =>
                cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun _ _ hs => by simp [Value.StructAlong] at hs),
          (fun _ _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
          (fun _ _ _ _ _ _ he => by cases he),
          fun hb => Value.bare_resLoan_m149A.mpr (Value.bare_resLoan_m149A.mp hb),
          fun _ hd => hd,
          (fun _ hp => by
            cases res with
            | true => exact hp
            | false => exact hp)⟩)
  | activatedResLoan hr hα hβ hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_sameP_m160A hrd hwr (by
        simp only [Value.peelW_m155I]
        exact ⟨(fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun _ _ hs => by simp [Value.StructAlong] at hs),
          (fun _ _ _ _ _ _ he => by
            cases he
            exact ⟨_, _, _, _, _, rfl⟩),
          (fun _ _ he => by cases he), (fun _ _ _ _ _ _ he => by cases he), fun hb => hb,
          fun _ hd => hd, fun _ hp => hp⟩)
  | enlargeCyclicSets he => exact hA.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he)

/-! ### The run -/

/-- **An ending run keeps the run's node invariant** (twin of `ReorgEnd.nodesOK`). -/
theorem ReorgEnd.runRes_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hsteps : ReorgEnd D Δ Γ Ω Ω') (h : Env.NodesOK (RunRes_m211B D Γ.live) Ω) :
    Env.NodesOK (RunRes_m211B D Γ.live) Ω' := by
  induction hsteps with
  | refl => exact h
  | tail _ hlast ih => exact hlast.runRes_m211B ih

/-- **The shared-borrow batch keeps the current frame's form**: each step writes a dead shared
    borrow, a leaf. -/
theorem ShrEnvEnd.curAnchOK_m211B {Ξ : BC.LftCtx} {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env} (h : ShrEnvEnd Ξ Ω Ω')
    (hA : Env.CurAnchOK_m211B G H Ω) : Env.CurAnchOK_m211B G H Ω' := by
  induction h with
  | refl => exact hA
  | tail _ hlast ih =>
      cases hlast with
      | kill hr hd hw =>
          exact ih.envWrite hr hw fun _ _ _ _ _ hrd hwr _ hok => hok.write_leafP_m160A hrd hwr
            (fun e => by
              cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)

/-- **A checked ending run keeps the current frame's form and the run's node invariant**, given
    the deadness of the activated reserved loans at its end (each intermediate state is the
    source of a checked step, well formed in `Ξ`). -/
theorem ReorgEnd.Checked.curAnchOK_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env}
    (hsteps : ReorgEnd.Checked D Δ Ξ Ω Ω') (hG : ∀ a ∈ G, BC.LftLive Ξ a)
    (hT : Env.ArlDeadIn_m211B Ξ.live Ω') (hA : Env.CurAnchOK_m211B G H Ω)
    (hN : Env.NodesOK (RunRes_m211B D Ξ.live) Ω) :
    Env.CurAnchOK_m211B G H Ω' ∧ Env.NodesOK (RunRes_m211B D Ξ.live) Ω' := by
  induction hsteps with
  | refl => exact ⟨hA, hN⟩
  | tail _ hlast ih =>
      obtain ⟨hwfY, -, hstep, -⟩ := hlast
      obtain ⟨hAY, hNY⟩ := ih (hwfY.arlDeadIn_m211B fun a ha =>
        (Env.hctx_live_mem_iff _ _ a).2 (.inl ha))
      exact ⟨hstep.curAnchOK_m211B hG hNY hT hAY, hstep.runRes_m211B hNY⟩

/-- **Field `run` of the former step-F residue** (`Env.CurAnchStepF_m207B`, deleted in round
    m211B): across the runtime phase of the relaxed End (the shared-borrow batch, `ReorgEnd.Checked`), its metadata
    End and the drop of the dead hidden lifetimes, part `mb` of the current frame's anchor form
    at the post-phase walk's start, from the third `…IfHard` premise at the entry. When every
    named root of the current frame is endable the conclusion is vacuous; otherwise the premise
    gives the per-root form and the give-back facts, (C2) comes from the entry's
    well-formedness (`Env.anchCleanP_root_m160A`), the cyclic clauses from its closed cycles, and
    the run keeps m149A's form on the current frame (`ReorgEnd.Checked.curAnchOK_m211B`) against
    `G = live(kill(Γ, Α)) ∪ prot(kill(Γ, Α), Ω)`, which the exit's set contains
    (`Env.protKill_exit_m194I`); the activated reserved loans of the run's end are dead by
    `ReorgInvariant.wellFormed` and the kept hidden lifetimes. -/
theorem Env.curAnchStepF_run_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env} {Ω_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hca : Env.CurAnchIfHard_m201I D Δ (Γ.kill Alpha) Ω)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hif : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω_f) (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
    Env.CurAnchHard_m205B (Γ.endLifetimes Alpha)
      (fun x => ∀ v, (BC.Binder.named x, v) ∈ Ω.curFrame.bindings →
        v.Endable D Δ (Γ.kill Alpha)) Ω'.dropDeadHidden := by
  classical
  intro x root hm hE
  have hhard : ∃ (y : String) (v : Value), (BC.Binder.named y, v) ∈ Ω.curFrame.bindings ∧
      ¬ v.Endable D Δ (Γ.kill Alpha) := by
    by_contra hno
    exact hE fun v hv => by
      by_contra hne
      exact hno ⟨x, v, hv, hne⟩
  obtain ⟨hform, hnodes⟩ := hca hhard
  have hcc : Ω.ClosedCycles := by simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hG : ∀ a ∈ (Γ.kill Alpha).live ∪ Env.prot (Γ.kill Alpha) Ω,
      BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) a := by
    intro a ha
    show a ∈ (Env.hctx (Γ.kill Alpha) Ω).live
    rw [Env.hctx_live_mem_iff]
    rcases Finset.mem_union.mp ha with h | h
    · exact .inl h
    · exact .inr (List.mem_toFinset.mp (Env.prot_subset_hidden _ Ω h))
  /- the entry -/
  have hA0 : Env.CurAnchOK_m211B ((Γ.kill Alpha).live ∪ Env.prot (Γ.kill Alpha) Ω)
      (fun _ _ => False) Ω := by
    intro i y r hi hget
    have hmem : (BC.Binder.named y, r) ∈ Ω.curFrame.bindings := by
      rw [← Env.curFrame_bindings_getElem? hi] at hget
      exact List.mem_of_getElem? hget
    exact Value.AnchStored_m151D.toAnchOK_m151D (hform y r hmem)
      (Env.anchCleanP_root_m160A hwf hcc hget)
  have hN0 : Env.NodesOK (RunRes_m211B D (Env.hctx (Γ.kill Alpha) Ω).live) Ω := by
    intro π r hpos hvis hr
    refine ⟨hnodes π r hpos hvis hr, ?_⟩
    obtain ⟨h1, h2⟩ := hcc.not_visible_cyclic hvis hr
    cases r with
    | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact absurd rfl (h1 vis ℓ Α_c α τ_f τs)
    | cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs =>
        exact absurd rfl (h2 ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs)
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
    | bot | fnPtr | ifThenElse =>
        simp [CycRes_m211B]
  /- the shared-borrow batch -/
  have hshr : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    Env.endHardShrBorrows_shr (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hre : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) := ShrEnvEnd.reorgEnd hshr
  /- the activated reserved loans at the run's end -/
  have hΩf : Env.ArlDeadIn_m211B (Env.hctx (Γ.kill Alpha) Ω).live Ω_f := by
    refine hif.wellFormed.arlDeadIn_m211B fun a ha => ?_
    rw [Env.hctx_live_mem_iff] at ha ⊢
    rcases ha with h | h
    · exact .inl h
    · exact .inr ((ReorgEnd.hidden_iff (Relation.ReflTransGen.trans hre
        hchecked.toReorgEnd) a).mpr h)
  /- the run -/
  obtain ⟨hAf, -⟩ := hchecked.curAnchOK_m211B hG hΩf (hshr.curAnchOK_m211B hA0)
    (hre.runRes_m211B hN0)
  have hAE := hAf.endLifetimes hend
  /- the root at the walk's start -/
  rw [Env.curFrame_bindings_dropDeadHidden] at hm
  obtain ⟨⟨b, w⟩, hw, hbw⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at hbw
  obtain ⟨rfl, rfl⟩ := hbw
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hw
  have hget : Ω'.bindings[i]? = some (.named x, w) := by
    rw [← Env.curFrame_bindings_getElem? hi, List.getElem?_eq_getElem hi, hgi]
  have hmb := (Value.AnchOK_m149A.toStored_m151D (hAE i x w hi hget)).anchMB_m625A
  have hset : (Γ.kill Alpha).live ∪ Env.prot (Γ.kill Alpha) Ω ⊆
      (Γ.endLifetimes Alpha).live ∪ Env.prot (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _
        (Env.protKill_exit_m194I hshr hchecked hend (List.Perm.refl _) h)
  unfold Value.AnchMBP_m207B
  rw [Value.peelW_dropDeadHidden_m155I]
  exact Value.AnchMB_m207B.mono hmb hset

end BorrowCheck.LLBCA
