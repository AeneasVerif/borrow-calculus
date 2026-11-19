module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchDef
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitOSV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

@[expose] public section

/-!
# `outer_anchor` across the runtime phase of `Reorg-EndLifetimes` (round m149A, plan item P1)

The twin of `Core/OuterExit.lean` for the conjunct `outer_anchor` in its corrected form
`Env.OuterAnch_m148I` (OAV, (C1′) on every loan-like direct child, (C2); `Core/OuterAnchDef.lean`).
The three parts are read on the named bindings of the frames below the current one, against a
fixed target set `G` (the frozen lifetimes of `Γ^Ω`) and a fixed pin predicate `H`
(`Env.anchPin_m149A`), as one value predicate per binding root, `Value.AnchOK_m149A`. A
configuration is an activated reserved loan at a visible path `Q` (`Value.AnchorAt_m149A`) with
* its direct child `c` (part `direct`, (C1′): `Value.DirectOK_m149A` = `Value.AnchChildOk_m148I`),
  or
* its fake loan's given-back value `v` and a structural path `R` of `v` (parts `clean` (C2) and
  `mb` (OAV)).

A write of one node `nt` over `old` at `W` keeps the predicate in two ways:
* `Value.AnchOK_m149A.write_same`: `nt` has the shape of `old` (same children, same visible
  children, same headers read by the predicate): the resets of a current lifetime that write a
  node with a visible child;
* `Value.AnchOK_m149A.write_new` (and `write_leaf`): the three positions where a configuration can
  pass through `W` are excluded or harmless: `W` visible (then `outer_frozen` /
  `Env.OuterCycleFree` exclude the rule), `W` the direct child (then (C1′) excludes it), `W`
  structural in a given-back value (then (C2) excludes it, or `nt` is not structural, not a
  mutable borrow, not a bare-write site).

Every rule of `DirectReorgEnd` keeps the conjunct (`DirectReorgEnd.anchOK_m149A`), with only
`outer_frozen` and `Env.OuterCycleFree` as side facts; so does `Env.EndLifetimes`
(`Env.OuterAnch_m148I.endLifetimes_m149A`). m147's form `Env.OuterAnch_m147D` alone is not kept
(m148I: `outerAnch_not_step_unit_m148I`, rule `virtualMutLoan`).
-/

namespace BorrowCheck.LLBCA

/-! ### Configurations -/

/-- `root` has, at the visible path `Q`, an activated reserved loan with content `c`. -/
def Value.AnchorAt_m149A (root : Value) (Q : PathElems) (c : Value) : Prop :=
  root.VisibleAlong Q ∧
    ∃ a τ_p₁ τ_c₁ β τ_f, Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)

/-- (C1′) on one direct child against the target set `G`: m148's `Value.AnchChildOk_m148I`. -/
abbrev Value.DirectOK_m149A (G : Finset Lifetime) (c : Value) : Prop :=
  c.AnchChildOk_m148I (fun α₀ => α₀ ∈ G)

/-- `outer_anchor` (with (C1′)) on one binding root, against the target set `G` and the pin
    predicate `H`. -/
structure Value.AnchOK_m149A (G : Finset Lifetime) (H : Lifetime → Lifetime → Prop)
    (root : Value) : Prop where
  direct : ∀ Q c, root.AnchorAt_m149A Q c → c.DirectOK_m149A G
  clean : ∀ Q γ v R n, root.AnchorAt_m149A Q (.fakeMutLoan γ v) → v.StructAlong R → Read v R n →
    ¬ n.BareWriteSite_m147D
  mb : ∀ Q γ v R ℓ α₀ α τ_p_0 τ_p w, root.AnchorAt_m149A Q (.fakeMutLoan γ v) →
    v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    root.PinnableAlong (H α₀) (Q ++ .loan :: .loan :: R) → α₀ ∈ G

/-- `nt` has the shape of `old`: what a reset of a current lifetime writes. -/
structure Value.SameShape_m149A (old nt : Value) : Prop where
  child : ∀ e, nt.childAt e = old.childAt e
  vis : ∀ e, nt.visibleChildAt e = old.visibleChildAt e
  struct : ∀ e P, nt.StructAlong (e :: P) → old.StructAlong (e :: P)
  arl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c →
    ∃ a' τ_p₁' τ_c₁' β' τ_f', old = .activatedResLoan a' τ_p₁' τ_c₁' β' τ_f' c
  fml : ∀ γ v, nt = .fakeMutLoan γ v → ∃ γ', old = .fakeMutLoan γ' v
  mb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
    ∃ α' τ_p_0' τ_p', old = .mutBorrow ℓ α₀ α' τ_p_0' τ_p' w
  bare : nt.BareWriteSite_m147D → old.BareWriteSite_m147D
  direct : ∀ G, old.DirectOK_m149A G → nt.DirectOK_m149A G
  pin : ∀ H, old.PinBlocks H → nt.PinBlocks H

/-! ### Writes below a node keep its header -/

theorem Value.bare_resLoan_m149A {res : Bool} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Ty} {v : Value} {vis : Bool} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} :
    (Value.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs).BareWriteSite_m147D ↔ vis = false := by
  cases vis with
  | false => simp [Value.BareWriteSite_m147D]
  | true => simp [Value.BareWriteSite_m147D]

theorem Value.bare_cyclicResLoan_m149A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v).BareWriteSite_m147D ↔ vis = false := by
  cases vis with
  | false => simp [Value.BareWriteSite_m147D]
  | true => simp [Value.BareWriteSite_m147D]

theorem Write.bare_of_cons_m149A {old new r : Value} {e : PathElem} {S : PathElems}
    (hw : Write old (e :: S) new r) (h : r.BareWriteSite_m147D) : old.BareWriteSite_m147D := by
  cases hw with
  | base hP => cases hP
  | var hv _ hout | derefBox hv _ hout | derefMutBorrow hv _ hout | cyclicMutBorrow hv _ hout
  | pinnedMutBorrow hv _ hout | virtualMutLoan hv _ hout | fakeMutLoan hv _ hout
  | bot hv _ hout | deadMutBorrow hv _ hout | deadShrBorrow hv _ hout
  | shrLoan hv _ hout | activatedResBorrow hv _ hout
  | activatedResLoan hv _ hout | ifThenElse hv _ hout =>
      subst hv hout
      exact h
  | resLoan hv _ hout =>
      subst hv hout
      rw [Value.bare_resLoan_m149A] at h ⊢
      exact h
  | cyclicResLoan hv _ hout =>
      subst hv hout
      rw [Value.bare_cyclicResLoan_m149A] at h ⊢
      exact h
  | fieldTuple hv _ _ hout | fieldAdt hv _ _ hout =>
      subst hv hout
      exact h

theorem Write.directOK_of_cons_m149A {old new r : Value} {e : PathElem} {S : PathElems}
    (hw : Write old (e :: S) new r) (G : Finset Lifetime) (h : old.DirectOK_m149A G) :
    r.DirectOK_m149A G := by
  cases hw with
  | base hP => cases hP
  | var hv _ hout | derefBox hv _ hout | derefMutBorrow hv _ hout | cyclicMutBorrow hv _ hout
  | pinnedMutBorrow hv _ hout | virtualMutLoan hv _ hout | fakeMutLoan hv _ hout
  | bot hv _ hout | deadMutBorrow hv _ hout | deadShrBorrow hv _ hout
  | shrLoan hv _ hout | activatedResBorrow hv _ hout | resLoan hv _ hout
  | activatedResLoan hv _ hout | cyclicResLoan hv _ hout | ifThenElse hv _ hout =>
      subst hv hout
      exact h
  | fieldTuple hv _ _ hout | fieldAdt hv _ _ hout =>
      subst hv hout
      exact h

/-- A write through an activated reserved loan keeps its header and writes its content. -/
theorem Write.cons_inv_arl_m149A {old nv : Value} {e : PathElem} {S : PathElems}
    {a β : Option Lifetime} {τ_p₁ τ_c₁ τ_f : BC.Ty} {c' : Value}
    (h : Write old (e :: S) nv (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c')) :
    ∃ c, old = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c ∧ Write c S nv c' ∧ e = .loan := by
  cases h with
  | activatedResLoan hv hP hout hinner =>
      injection hP with he hS
      subst he hS hv
      injection hout with h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6
      exact ⟨_, rfl, hinner, rfl⟩
  | _ => simp_all

theorem Write.nil_inv_m149A {v nt out : Value} (h : Write v [] nt out) : out = nt :=
  (Read.det h.readback (.base rfl rfl)).symm

/-! ### Structural paths -/

theorem Value.structAlong_append_m149A {v r : Value} {P U : PathElems} (h : Read v P r) :
    v.StructAlong (P ++ U) ↔ v.StructAlong P ∧ r.StructAlong U := by
  constructor
  · intro hs
    have hv := (Read.visibleAlong_append h U).mp (Value.StructAlong.visibleAlong_m146D hs)
    have he := Value.StructAlong.edges_m146D hs
    exact ⟨Value.StructAlong.of_visibleAlong_m146D hv.1 fun e he' =>
        he e (List.mem_append_left U he'),
      Value.StructAlong.of_visibleAlong_m146D hv.2 fun e he' =>
        he e (List.mem_append_right P he')⟩
  · rintro ⟨h1, h2⟩
    refine Value.StructAlong.of_visibleAlong_m146D ((Read.visibleAlong_append h U).mpr
      ⟨Value.StructAlong.visibleAlong_m146D h1, Value.StructAlong.visibleAlong_m146D h2⟩) ?_
    intro e he'
    rcases List.mem_append.mp he' with hm | hm
    · exact Value.StructAlong.edges_m146D h1 e hm
    · exact Value.StructAlong.edges_m146D h2 e hm

/-- A structural path not passing strictly through the written position stays structural back
    across the write. -/
theorem Value.structAlong_back_m149A {v₀ v nt : Value} {Z R : PathElems}
    (hw : Write v₀ Z nt v) (hR : v.StructAlong R) (hne : ∀ e S, R ≠ Z ++ e :: S) :
    v₀.StructAlong R :=
  Value.StructAlong.of_visibleAlong_m146D
    ((hw.visibleAlong_iff R hne).mp (Value.StructAlong.visibleAlong_m146D hR))
    (Value.StructAlong.edges_m146D hR)

/-! ### Reading a configuration back across a write -/

/-- **The anchor back across a write.** Either the write is at or above the anchor (`W ≤ Q`),
    or the anchor is one of the source, unchanged together with everything below it, or the write
    is inside its content. -/
theorem Value.anchorAt_back_m149A {root out nt c : Value} {W Q : PathElems}
    (hw : Write root W nt out) (hA : out.AnchorAt_m149A Q c) :
    (∃ U, Q = W ++ U ∧ root.VisibleAlong W ∧ nt.VisibleAlong U ∧
      ∃ a τ_p₁ τ_c₁ β τ_f, Read nt U (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) ∨
    ∃ c₀, root.AnchorAt_m149A Q c₀ ∧
      (((∀ X U, Q ++ X ≠ W ++ U) ∧ c₀ = c) ∨ ∃ Z, W = Q ++ .loan :: Z ∧ Write c₀ Z nt c) := by
  obtain ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ := hA
  rcases hw.read_cases hrK with ⟨hdisj, hr₀⟩ | ⟨S, rfl, hnS⟩ | ⟨S, hWS, hSne, old', hold', hwo⟩
  · right
    refine ⟨c, ⟨(hw.visibleAlong_iff Q fun e S he => hdisj.1 ⟨e :: S, he.symm⟩).mp hvis,
      a, τ_p₁, τ_c₁, β, τ_f, hr₀⟩, .inl ⟨fun X U hXU => ?_, rfl⟩⟩
    have hW : W <+: Q ++ X := ⟨U, hXU.symm⟩
    rcases List.prefix_or_prefix_of_prefix (List.prefix_append Q X) hW with h1 | h1
    · exact hdisj.2 h1
    · exact hdisj.1 h1
  · left
    obtain ⟨hvW, hvS⟩ := (Read.visibleAlong_append hw.readback S).mp hvis
    refine ⟨S, rfl, (hw.visibleAlong_iff W fun e S' h' => ?_).mp hvW, hvS,
      a, τ_p₁, τ_c₁, β, τ_f, hnS⟩
    have := congrArg List.length h'
    simp at this
  · right
    cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨c₀, rfl, hwc, rfl⟩ := Write.cons_inv_arl_m149A hwo
        refine ⟨c₀, ⟨(hw.visibleAlong_iff Q fun e' S' h' => ?_).mp hvis,
          a, τ_p₁, τ_c₁, β, τ_f, hold'⟩, .inr ⟨S, hWS, hwc⟩⟩
        have := congrArg List.length h'
        rw [hWS] at this
        simp at this

/-- The content of an anchor, read one step below it. -/
theorem Value.AnchorAt_m149A.read_loan {root c : Value} {Q : PathElems}
    (h : root.AnchorAt_m149A Q c) : Read root (Q ++ [.loan]) c := by
  obtain ⟨-, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ := h
  exact hrK.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)

/-- The read of a structural configuration's end node from the root. -/
theorem Value.AnchorAt_m149A.read_end {root v n : Value} {γ : Option Lifetime} {Q R : PathElems}
    (h : root.AnchorAt_m149A Q (.fakeMutLoan γ v)) (hn : Read v R n) :
    Read root (Q ++ .loan :: .loan :: R) n := by
  obtain ⟨-, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ := h
  exact hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, hn⟩⟩)

/-- The given-back value of an anchor, read below a path through its fake loan. -/
theorem Value.AnchorAt_m149A.read_inner {root v r : Value} {γ : Option Lifetime}
    {Q Z : PathElems} (h : root.AnchorAt_m149A Q (.fakeMutLoan γ v))
    (hr : Read root (Q ++ .loan :: .loan :: Z) r) : Read v Z r := by
  obtain ⟨-, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ := h
  obtain ⟨m, hm, hmZ⟩ := hr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmZ
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  obtain ⟨c', hc', hcr'⟩ := Read.cons_iff.mp hcr
  simp only [Value.childAt, Option.some.injEq] at hc'
  subst hc'
  exact hcr'

/-- Pinnability back across a write the path does not extend. -/
theorem Value.pinnable_back_nonext_m149A {H : Lifetime → Prop} {root out nt n : Value}
    {W T : PathElems} (hw : Write root W nt out) (hT : Read out T n)
    (hne : ∀ U, T ≠ W ++ U) (hp : out.PinnableAlong H T) : root.PinnableAlong H T := by
  intro P₁ e P₂ y hP hy hb
  obtain ⟨y', hy', -⟩ := Read.split (π₀ := P₁) (π₁ := e :: P₂) (hP ▸ hT)
  rcases hw.read_cases hy' with ⟨-, hs⟩ | ⟨S, hS, -⟩ | ⟨S, -, hSne, old', hold, hwo⟩
  · rw [Read.det hy hs] at hb
    exact hp P₁ e P₂ y' hP hy' hb
  · exact hne (S ++ e :: P₂) (by rw [hP, hS, List.append_assoc])
  · cases S with
    | nil => exact hSne rfl
    | cons e' S =>
        rw [Read.det hy hold] at hb
        exact hp P₁ e P₂ y' hP hy' ((Write.head_cons hwo).1 H |>.mpr hb)

/-- Pinnability back across a write of a node of the same shape. -/
theorem Value.pinnable_back_same_m149A {H : Lifetime → Prop} {root out old nt n : Value}
    {W T : PathElems} (hr : Read root W old) (hw : Write root W nt out)
    (hs : old.SameShape_m149A nt) (hT : Read out T n) (hp : out.PinnableAlong H T) :
    root.PinnableAlong H T := by
  intro P₁ e P₂ y hP hy hbk
  obtain ⟨y', hy', -⟩ := Read.split (π₀ := P₁) (π₁ := e :: P₂) (hP ▸ hT)
  obtain ⟨y₀, hy₀, hrel⟩ := Write.read_back_sameChildren_m146D hr hw hs.child hy'
  obtain rfl := Read.det hy hy₀
  rcases hrel with rfl | ⟨-, rfl, rfl⟩ | ⟨e', Z, -, hwo⟩
  · exact hp P₁ e P₂ y hP hy' hbk
  · exact hp P₁ e P₂ _ hP hy' (hs.pin H hbk)
  · exact hp P₁ e P₂ y' hP hy' ((Write.head_cons hwo).1 H |>.mpr hbk)

/-! ### One write keeps `outer_anchor` on a root -/

/-- The anchor back across a write of a node of the same shape: the same anchor, with its
    content unchanged, or the written node itself, or written below. -/
theorem Value.anchorAt_back_same_m149A {root out old nt c : Value} {W Q : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hs : old.SameShape_m149A nt)
    (hA : out.AnchorAt_m149A Q c) :
    ∃ c₀, root.AnchorAt_m149A Q c₀ ∧ (c₀ = c ∨ (W = Q ++ [.loan] ∧ c₀ = old ∧ c = nt) ∨
      ∃ e Z, W = Q ++ .loan :: e :: Z ∧ Write c₀ (e :: Z) nt c) := by
  obtain ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ := hA
  have hvis₀ := Write.visibleAlong_back_sameVis_m146D hr hw hs.vis hvis
  obtain ⟨y, hy, hrel⟩ := Write.read_back_sameChildren_m146D hr hw hs.child hrK
  rcases hrel with rfl | ⟨rfl, rfl, hnt⟩ | ⟨e, Z, hWZ, hwy⟩
  · exact ⟨c, ⟨hvis₀, a, τ_p₁, τ_c₁, β, τ_f, hy⟩, .inl rfl⟩
  · obtain ⟨a', τ_p₁', τ_c₁', β', τ_f', hold⟩ := hs.arl _ _ _ _ _ _ hnt.symm
    exact ⟨c, ⟨hvis₀, a', τ_p₁', τ_c₁', β', τ_f', hold ▸ hy⟩, .inl rfl⟩
  · obtain ⟨c₀, rfl, hwc, rfl⟩ := Write.cons_inv_arl_m149A hwy
    have hA₀ : root.AnchorAt_m149A Q c₀ := ⟨hvis₀, a, τ_p₁, τ_c₁, β, τ_f, hy⟩
    refine ⟨c₀, hA₀, ?_⟩
    cases Z with
    | nil =>
        subst hWZ
        exact .inr (.inl ⟨rfl, Read.det hA₀.read_loan hr, Write.nil_inv_m149A hwc⟩)
    | cons e' Z => exact .inr (.inr ⟨e', Z, hWZ, hwc⟩)

/-- **A write of a node of the same shape keeps `outer_anchor` on a root** (every reset of a
    current lifetime). -/
theorem Value.AnchOK_m149A.write_same {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop}
    {root out old nt : Value} {W : PathElems}
    (h : root.AnchOK_m149A G H) (hr : Read root W old) (hw : Write root W nt out)
    (hs : old.SameShape_m149A nt) : out.AnchOK_m149A G H := by
  /- the structural configurations, read back -/
  have key : ∀ {Q γ v R n}, out.AnchorAt_m149A Q (.fakeMutLoan γ v) → v.StructAlong R →
      Read v R n → ∃ γ₀ v₀ n₀, root.AnchorAt_m149A Q (.fakeMutLoan γ₀ v₀) ∧ v₀.StructAlong R ∧
        Read v₀ R n₀ ∧ (n₀ = n ∨ (n₀ = old ∧ n = nt) ∨ ∃ e Z, Write n₀ (e :: Z) nt n) := by
    intro Q γ v R n hA hR hn
    obtain ⟨c₀, hA₀, hrel⟩ := Value.anchorAt_back_same_m149A hr hw hs hA
    rcases hrel with rfl | ⟨-, rfl, hnt⟩ | ⟨e, Z, hWZ, hwc⟩
    · exact ⟨γ, v, n, hA₀, hR, hn, .inl rfl⟩
    · obtain ⟨γ', hγ'⟩ := hs.fml _ _ hnt.symm
      subst hγ'
      exact ⟨γ', v, n, hA₀, hR, hn, .inl rfl⟩
    · obtain ⟨v₀, rfl, hwv, rfl⟩ := Write.cons_inv_fakeMutLoan_m146D hwc
      have hrv : Read v₀ Z old := hA₀.read_inner (by rw [← hWZ]; exact hr)
      refine ⟨γ, v₀, ?_⟩
      obtain ⟨y, hy, hrel'⟩ := Write.read_back_sameChildren_m146D hrv hwv hs.child hn
      refine ⟨y, hA₀, Value.StructAlong.of_visibleAlong_m146D
        (Write.visibleAlong_back_sameVis_m146D hrv hwv hs.vis
          (Value.StructAlong.visibleAlong_m146D hR)) (Value.StructAlong.edges_m146D hR), hy, ?_⟩
      rcases hrel' with rfl | ⟨-, rfl, rfl⟩ | ⟨e', Z', -, hwy⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr ⟨e', Z', hwy⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro Q c hA
    obtain ⟨c₀, hA₀, hrel⟩ := Value.anchorAt_back_same_m149A hr hw hs hA
    have hd := h.direct Q c₀ hA₀
    rcases hrel with rfl | ⟨-, rfl, rfl⟩ | ⟨e, Z, -, hwc⟩
    · exact hd
    · exact hs.direct G hd
    · exact Write.directOK_of_cons_m149A hwc G hd
  · intro Q γ v R n hA hR hn hb
    obtain ⟨γ₀, v₀, n₀, hA₀, hR₀, hn₀, hrel⟩ := key hA hR hn
    have hc := h.clean Q γ₀ v₀ R n₀ hA₀ hR₀ hn₀
    rcases hrel with rfl | ⟨rfl, rfl⟩ | ⟨e, Z, hwn⟩
    · exact hc hb
    · exact hc (hs.bare hb)
    · exact hc (Write.bare_of_cons_m149A hwn hb)
  · intro Q γ v R ℓ α₀ α τ_p_0 τ_p w hA hR hn hpin
    obtain ⟨γ₀, v₀, n₀, hA₀, hR₀, hn₀, hrel⟩ := key hA hR hn
    have hpin₀ := Value.pinnable_back_same_m149A hr hw hs (hA.read_end hn) hpin
    rcases hrel with rfl | ⟨rfl, hnt⟩ | ⟨e, Z, hwn⟩
    · exact h.mb Q γ₀ v₀ R ℓ α₀ α τ_p_0 τ_p w hA₀ hR₀ hn₀ hpin₀
    · obtain ⟨α', τ_p_0', τ_p', hold⟩ := hs.mb _ _ _ _ _ _ hnt.symm
      subst hold
      exact h.mb Q γ₀ v₀ R ℓ α₀ α' τ_p_0' τ_p' w hA₀ hR₀ hn₀ hpin₀
    · obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwn
      exact h.mb Q γ₀ v₀ R ℓ α₀ α τ_p_0 τ_p w₀ hA₀ hR₀ hn₀ hpin₀

/-- **A write of a new node keeps `outer_anchor` on a root** when the three positions where a
    configuration can pass through the written node are excluded or harmless. -/
theorem Value.AnchOK_m149A.write_new {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop}
    {root out old nt : Value} {W : PathElems}
    (h : root.AnchOK_m149A G H) (hr : Read root W old) (hw : Write root W nt out)
    (hVis : root.VisibleAlong W → ((∃ e c, nt.visibleChildAt e = some c) ∨
      (∃ a τ_p₁ τ_c₁ β τ_f c, nt = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) → False)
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
    · exfalso
      refine hVis hvW ?_
      cases U with
      | nil => exact .inr ⟨a, τ_p₁, τ_c₁, β, τ_f, c, Read.det (.base rfl rfl) hrU⟩
      | cons e U =>
          obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvU
          exact .inl ⟨e, c', hc'⟩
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

/-- A write of a leaf node (no visible child, no activated reserved loan) keeps `outer_anchor`
    on a root when it keeps (C1′) at a direct child and creates no bare-write site. -/
theorem Value.AnchOK_m149A.write_leaf {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop}
    {root out old nt : Value} {W : PathElems}
    (h : root.AnchOK_m149A G H) (hr : Read root W old) (hw : Write root W nt out)
    (hv : ∀ e, nt.visibleChildAt e = none)
    (ha : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hd : old.DirectOK_m149A G → nt.DirectOK_m149A G)
    (hb : ¬ old.BareWriteSite_m147D → ¬ nt.BareWriteSite_m147D) : out.AnchOK_m149A G H := by
  have hnv : ∀ e c, nt.visibleChildAt e ≠ some c := fun e c he => by
    rw [hv e] at he
    cases he
  refine h.write_new hr hw (fun _ hx => ?_) (fun _ _ _ hdo => ⟨hd hdo, fun γ v he => ?_⟩)
    (fun _ _ _ _ _ _ _ _ hnb => ⟨hb hnb, fun e P hs => ?_, fun ℓ α₀ α τ_p_0 τ_p w he => ?_⟩)
  · rcases hx with ⟨e, c, hc⟩ | ⟨a, τ_p₁, τ_c₁, β, τ_f, c, he⟩
    · exact hnv e c hc
    · exact ha a τ_p₁ τ_c₁ β τ_f c he
  · subst he
    exact hnv .loan _ rfl
  · obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp (Value.StructAlong.visibleAlong_m146D hs)
    exact hnv e c hc
  · subst he
    exact hnv .deref _ rfl

/-! ### `outer_anchor` on the outer named bindings -/

/-- `outer_anchor` (with (C1′)) on every named binding of the frames below the current one. -/
def Env.AnchOKAll_m149A (G : Finset Lifetime) (H : Lifetime → Lifetime → Prop) (Ω : Env) :
    Prop :=
  ∀ i x root, Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    root.AnchOK_m149A G H

/-- **One write keeps `outer_anchor`** when it keeps it on the written root (if that root is an
    outer named binding). -/
theorem Env.AnchOKAll_m149A.envWrite {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop}
    {Ω Ω' : Env} {π : Path} {old nt : Value}
    (h : Env.AnchOKAll_m149A G H Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω')
    (hval : ∀ x root out, Ω.curFrame.bindings.length ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x, root) → Read root π.projs old →
      Write root π.projs nt out → root.AnchOK_m149A G H → out.AnchOK_m149A G H) :
    Env.AnchOKAll_m149A G H Ω' := by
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
  intro i x v hi hgi
  rw [hlen] at hi
  rw [hbind] at hgi
  by_cases hiπ : i = π.pos
  · subst hiπ
    rw [List.getElem?_set_self hπlt] at hgi
    simp only [Option.some.injEq, Prod.mk.injEq] at hgi
    obtain ⟨rfl, rfl⟩ := hgi
    exact hval x root _ hi hget hrd hwr (h _ x root hi hget)
  · rw [List.getElem?_set_ne (Ne.symm hiπ)] at hgi
    exact h i x v hi hgi

/-! ### Erasing the stored cyclic sets -/

theorem Value.directOK_eraseCyclicSets_m149A (G : Finset Lifetime) (v : Value) :
    v.eraseCyclicSets.DirectOK_m149A G ↔ v.DirectOK_m149A G := by
  cases v with
  | bot ov τ =>
      cases ov with
      | none => exact Iff.rfl
      | some w => exact Iff.rfl
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => exact Iff.rfl
      | some w => exact Iff.rfl
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | fnPtr | ifThenElse => exact Iff.rfl

theorem Value.bare_eraseCyclicSets_m149A (v : Value) :
    v.eraseCyclicSets.BareWriteSite_m147D ↔ v.BareWriteSite_m147D := by
  cases v with
  | bot ov τ =>
      cases ov with
      | none => exact Iff.rfl
      | some w => exact Iff.rfl
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => exact Iff.rfl
      | some w => exact Iff.rfl
  | resLoan =>
      simp only [Value.eraseCyclicSets, Value.bare_resLoan_m149A]
  | cyclicResLoan =>
      simp only [Value.eraseCyclicSets, Value.bare_cyclicResLoan_m149A]
  | cyclicMutLoan vis =>
      cases vis with
      | false => simp [Value.eraseCyclicSets, Value.BareWriteSite_m147D]
      | true => simp [Value.eraseCyclicSets, Value.BareWriteSite_m147D]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan
  | box | adt | fnPtr | ifThenElse => exact Iff.rfl

theorem Value.structAlong_eraseCyclicSets_m149A {v v₁ : Value} {P : PathElems}
    (he : v.eraseCyclicSets = v₁.eraseCyclicSets) (h : v.StructAlong P) : v₁.StructAlong P := by
  refine Value.StructAlong.of_visibleAlong_m146D ?_ (Value.StructAlong.edges_m146D h)
  rw [← Value.visibleAlong_eraseCyclicSets, ← he, Value.visibleAlong_eraseCyclicSets]
  exact Value.StructAlong.visibleAlong_m146D h

theorem Value.anchorAt_eraseCyclicSets_m149A {root root' c : Value} {Q : PathElems}
    (he : root'.eraseCyclicSets = root.eraseCyclicSets) (hA : root'.AnchorAt_m149A Q c) :
    ∃ c₁, root.AnchorAt_m149A Q c₁ ∧ c₁.eraseCyclicSets = c.eraseCyclicSets := by
  obtain ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ := hA
  obtain ⟨r₁, hr₁, hre⟩ := hrK.cyclicSetsEq he
  obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets hre.symm
  refine ⟨u, ⟨?_, a, τ_p₁, τ_c₁, β, τ_f, hr₁⟩, hu⟩
  rw [← Value.visibleAlong_eraseCyclicSets, ← he, Value.visibleAlong_eraseCyclicSets]
  exact hvis

/-- `outer_anchor` on a root only reads what the stored cyclic sets do not affect. -/
theorem Value.AnchOK_m149A.of_eraseCyclicSets {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {root root' : Value} (h : root.AnchOK_m149A G H)
    (he : root'.eraseCyclicSets = root.eraseCyclicSets) : root'.AnchOK_m149A G H := by
  have key : ∀ {Q γ v R n}, root'.AnchorAt_m149A Q (.fakeMutLoan γ v) → v.StructAlong R →
      Read v R n → ∃ u n₁, root.AnchorAt_m149A Q (.fakeMutLoan γ u) ∧ u.StructAlong R ∧
        Read u R n₁ ∧ n.eraseCyclicSets = n₁.eraseCyclicSets := by
    intro Q γ v R n hA hR hn
    obtain ⟨c₁, hA₁, hc₁⟩ := Value.anchorAt_eraseCyclicSets_m149A he hA
    obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets hc₁
    obtain ⟨n₁, hn₁, hne⟩ := hn.cyclicSetsEq hu.symm
    exact ⟨u, n₁, hA₁, Value.structAlong_eraseCyclicSets_m149A hu.symm hR, hn₁, hne⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Q c hA
    obtain ⟨c₁, hA₁, hc₁⟩ := Value.anchorAt_eraseCyclicSets_m149A he hA
    rw [← Value.directOK_eraseCyclicSets_m149A, ← hc₁, Value.directOK_eraseCyclicSets_m149A]
    exact h.direct Q c₁ hA₁
  · intro Q γ v R n hA hR hn hb
    obtain ⟨u, n₁, hA₁, hR₁, hn₁, hne⟩ := key hA hR hn
    rw [← Value.bare_eraseCyclicSets_m149A, hne, Value.bare_eraseCyclicSets_m149A] at hb
    exact h.clean Q γ u R n₁ hA₁ hR₁ hn₁ hb
  · intro Q γ v R ℓ α₀ α τ_p_0 τ_p w hA hR hn hpin
    obtain ⟨u, n₁, hA₁, hR₁, hn₁, hne⟩ := key hA hR hn
    obtain ⟨w₁, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hne.symm
    refine h.mb Q γ u R ℓ α₀ α τ_p_0 τ_p w₁ hA₁ hR₁ hn₁ ?_
    intro P₁ e P₂ y hP hy hb
    obtain ⟨y', hy', hye⟩ := hy.cyclicSetsEq he.symm
    refine hpin P₁ e P₂ y' hP hy' ?_
    rw [← Value.pinBlocks_eraseCyclicSets, ← hye, Value.pinBlocks_eraseCyclicSets]
    exact hb

/-- `outer_anchor` across `Env.CyclicSetsEq`. -/
theorem Env.AnchOKAll_m149A.of_cyclicSetsEq {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env} (h : Env.AnchOKAll_m149A G H Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.AnchOKAll_m149A G H Ω' := by
  intro i x root' hi hget'
  have hlen : ∀ Ω₀ : Env,
      Ω₀.eraseCyclicSets.curFrame.bindings.length = Ω₀.curFrame.bindings.length := by
    intro Ω₀
    rw [Env.eraseCyclicSets_curFrame, Env.eraseCyclicSets_bindings, List.length_map]
  have hi' : Ω.curFrame.bindings.length ≤ i := by
    rw [← hlen Ω, heq, hlen Ω']
    exact hi
  have hb := congrArg (fun Ω₀ : Env => Ω₀.bindings[i]?) heq
  simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, hget', Option.map_some] at hb
  obtain ⟨⟨b, root⟩, hget, hbr⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at hbr
  obtain ⟨rfl, hre⟩ := hbr
  exact (h i x root hi' hget).of_eraseCyclicSets hre.symm

/-! ### The rules -/

/-- A lifetime ended by a rule is not an initial lifetime visible in an outer named binding. -/
theorem Env.OuterFramesFrozen.vis_dead_m149A {Γf Ξ : BC.LftCtx} {Ω : Env}
    (hF : Env.OuterFramesFrozen Γf Ω) (hlive : ∀ a ∈ Γf.frozen, BC.LftLive Ξ a)
    {i : Nat} {x : String} {root old : Value} {W : PathElems}
    (hi : Ω.curFrame.bindings.length ≤ i) (hget : Ω.bindings[i]? = some (.named x, root))
    (hr : Read root W old) (hvis : root.VisibleAlong W) {α : Lifetime}
    (hα : α ∈ old.initLfts) (hd : BC.LftDead Ξ (some α)) : False := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings :=
    Env.mem_outFrames_bindings_iff.mpr ⟨i, hi, hget⟩
  have hf : α ∈ Γf.frozen :=
    hF x root hmem (Finset.mem_union_right _ (hr.initLfts_subset hvis hα))
  cases hd with
  | dead hdeq hn =>
      cases hdeq
      exact hn (hlive α hf)
  | emptyDead hdeq => cases hdeq

/-- No cycle entry at a visible path of an outer named binding. -/
theorem Env.OuterCycleFree.vis_m149A {Ω : Env} (hC : Ω.OuterCycleFree)
    {i : Nat} {x : String} {root old : Value} {W : PathElems}
    (hi : Ω.curFrame.bindings.length ≤ i) (hget : Ω.bindings[i]? = some (.named x, root))
    (hr : Read root W old) (hvis : root.VisibleAlong W) : old.isCycleEntry = false :=
  hC (π := ⟨i, W⟩) (.base (by simp [Env.lookup, hget]) hr) ⟨x, root, hget, hvis⟩ hi

/-- A lifetime of the target set is not ended by a rule. -/
theorem dead_not_mem_m149A {G : Finset Lifetime} {Ξ : BC.LftCtx}
    (hG : ∀ a ∈ G, BC.LftLive Ξ a) {α : Lifetime} (hα : α ∈ G) (hd : BC.LftDead Ξ (some α)) :
    False := by
  cases hd with
  | dead hdeq hn =>
      cases hdeq
      exact hn (hG α hα)
  | emptyDead hdeq => cases hdeq

theorem frozen_dead_m149A {Γf Ξ : BC.LftCtx} (hlive : ∀ a ∈ Γf.frozen, BC.LftLive Ξ a)
    {old : Value} {α : Lifetime} (hmem : α ∈ old.initLfts)
    (hold : old.toBC.lifetimes ∪ old.initLfts ⊆ Γf.frozen) (hd : BC.LftDead Ξ (some α)) :
    False :=
  dead_not_mem_m149A hlive (hold (Finset.mem_union_right _ hmem)) hd

/-- The shape of what a give-back writes at a structural position: no bare-write site, no
    structural child, no mutable borrow. -/
def Value.SafeEnd_m149A (nt : Value) : Prop :=
  ¬ nt.BareWriteSite_m147D ∧ (∀ e P, ¬ nt.StructAlong (e :: P)) ∧
    ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w

theorem Value.safeEnd_fml_m149A (γ : Option Lifetime) (v : Value) :
    (Value.fakeMutLoan γ v).SafeEnd_m149A :=
  ⟨fun hb => hb, fun e P => structAlong_fml_m147D γ v e P, fun _ _ _ _ _ _ he => by cases he⟩

theorem Value.safeEnd_arl_m149A (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
    (τ_f : BC.Ty) (c : Value) : (Value.activatedResLoan a τ_p τ_c β τ_f c).SafeEnd_m149A :=
  ⟨fun hb => hb, fun e P hs => by simp [Value.StructAlong] at hs,
    fun _ _ _ _ _ _ he => by cases he⟩

theorem Value.safeEnd_arb_m149A (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
    (τ_f : BC.Ty) (v : Value) : (Value.activatedResBorrow α τ_p β τ_f v).SafeEnd_m149A :=
  ⟨fun hb => hb, fun e P => structAlong_arb_m147D α β τ_p τ_f v e P,
    fun _ _ _ _ _ _ he => by cases he⟩

theorem Value.safeEnd_mutLoan_m149A (ℓ : LoanId) (α₀ α : Lifetime) (τ_f : BC.Ty)
    (τs : List BC.Ty) : (Value.mutLoan true ℓ α₀ α τ_f τs).SafeEnd_m149A :=
  ⟨fun hb => hb, fun e P hs => by simp [Value.StructAlong] at hs,
    fun _ _ _ _ _ _ he => by cases he⟩

theorem Value.safeEnd_cyclicResLoan_m149A (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ β : Lifetime)
    (τ_f : BC.Ty) (τs : List BC.Ty) (v : Value) :
    (Value.cyclicResLoan true ℓ Α_c β₀ β τ_f τs v).SafeEnd_m149A :=
  ⟨fun hb => hb, fun e P hs => by simp [Value.StructAlong] at hs,
    fun _ _ _ _ _ _ he => by cases he⟩

theorem Value.bare_mutLoan_m149A {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} : (Value.mutLoan vis ℓ α₀ α τ_f τs).BareWriteSite_m147D ↔ vis = false := by
  cases vis with
  | false => simp [Value.BareWriteSite_m147D]
  | true => simp [Value.BareWriteSite_m147D]

theorem Value.bare_cyclicMutLoan_m149A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} :
    (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).BareWriteSite_m147D ↔ vis = false := by
  cases vis with
  | false => simp [Value.BareWriteSite_m147D]
  | true => simp [Value.BareWriteSite_m147D]

theorem Value.bare_resBorrow_m149A {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Ty}
    {τs : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty} :
    (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).BareWriteSite_m147D ↔ res = false := by
  cases res with
  | false => simp [Value.BareWriteSite_m147D]
  | true => simp [Value.BareWriteSite_m147D]

set_option maxHeartbeats 1600000 in
/-- **One runtime step of `Reorg-EndLifetimes` keeps `outer_anchor`** (OAV, (C1′), (C2)) on the
    outer named bindings, against any target set `G` live in the step context, given
    `outer_frozen` against a frozen set live in the step context and no visible outer cycle
    entry (both kept by the step, `DirectReorgEnd.outerFramesFrozen_of_live`). Every rule of
    `DirectReorgEnd` is proved; no rule needs a premise beyond these. -/
theorem DirectReorgEnd.anchOK_m149A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γf Ξ : BC.LftCtx}
    {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env}
    (h : DirectReorgEnd D Δ Ξ Ω Ω') (hF : Env.OuterFramesFrozen Γf Ω) (hC : Ω.OuterCycleFree)
    (hlive : ∀ a ∈ Γf.frozen, BC.LftLive Ξ a) (hG : ∀ a ∈ G, BC.LftLive Ξ a)
    (hA : Env.AnchOKAll_m149A G H Ω) : Env.AnchOKAll_m149A G H Ω' := by
  cases h with
  | deadMutBorrow hr hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | pinnedMutBorrowReset hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | deadShrBorrow hr hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | shrBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | shrBorrowKill hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | shrLoan hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_same hrd hwr
        ⟨(fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun _ _ hs => by simp [Value.StructAlong] at hs),
          (fun _ _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
          (fun _ _ _ _ _ _ he => by cases he), fun hb => hb, fun _ hd => hd, fun _ hp => hp⟩
  | mutBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_same hrd hwr
        ⟨(fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun e _ hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => exact hs),
          (fun _ _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
          (fun _ _ _ _ _ _ he => by
            cases he
            exact ⟨_, _, _, rfl⟩),
          fun hb => hb, fun _ hd => hd, fun _ hp => hp⟩
  | @mutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f v_src Ω₁ Α_l
      P_src hb hl hdisj hd hα hw₁ hsrc hout hseq hw₂ =>
      have hA₁ := hA.envWrite hb hw₁ fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
      obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        (frozen_dead_m149A hlive (by simp [Value.initLfts]) hold hd).elim
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hl) hw₂
        fun _ _ _ hi hget hrd hwr hok => hok.write_new hrd hwr
          (fun hvis _ => hF₁.vis_dead_m149A hlive hi hget hrd hvis
            (by simp [Value.initLfts]) hd)
          (fun _ _ _ hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
          (fun _ _ _ _ _ _ _ _ hnb => by
            cases vis_l with
            | false => exact absurd (Value.bare_mutLoan_m149A.mpr rfl) hnb
            | true => exact Value.safeEnd_fml_m149A _ _)
  | @virtualMutLoan π_l π_src α₀ α α' v v_f v_src τ_f τs Α_l P_src hl hd hα hsrc hout hseq hw =>
      exact hA.envWrite hl hw fun _ _ _ hi hget hrd hwr hok => hok.write_new hrd hwr
        (fun hvis _ => hF.vis_dead_m149A hlive hi hget hrd hvis (by simp [Value.initLfts]) hd)
        (fun _ _ _ hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
        (fun _ _ _ _ _ _ _ _ _ => Value.safeEnd_fml_m149A _ _)
  | fakeMutLoan hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_same hrd hwr
        ⟨(fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun _ _ hs => by simp [Value.StructAlong] at hs),
          (fun _ _ _ _ _ _ he => by cases he),
          (fun _ _ he => by
            cases he
            exact ⟨_, rfl⟩),
          (fun _ _ _ _ _ _ he => by cases he), fun hb => hb, fun _ hd => hd, fun _ hp => hp⟩
  | cyclicMutBorrowKeep hr hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | cyclicMutLoan hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun hdo => hdo)
        (fun hnb hb => hnb (Value.bare_cyclicMutLoan_m149A.mpr
          (Value.bare_cyclicMutLoan_m149A.mp hb)))
  | mutBorrowCyclic hb hl hd hα hwv hw =>
      exact hA.envWrite hb hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src
      Ω₁ Α_l P_src hb hl hdisj hd hα hw₁ hsrc hout hseq hw₂ =>
      have hA₁ := hA.envWrite hb hw₁ fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
      obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hl) hw₂
        fun _ _ _ hi hget hrd hwr hok => hok.write_new hrd hwr
          (fun hvis _ => hF₁.vis_dead_m149A hlive hi hget hrd hvis
            (by simp [Value.initLfts]) hd)
          (fun _ _ _ hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
          (fun _ _ _ _ _ _ _ _ hnb => by
            cases vis_l with
            | false => exact absurd (Value.bare_mutLoan_m149A.mpr rfl) hnb
            | true => exact Value.safeEnd_fml_m149A _ _)
  | pinnedMutBorrowCyclic hb hl hd hα hwv hw =>
      exact hA.envWrite hb hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₁ hsrc hout hseq hw₂ =>
      have hA₁ := hA.envWrite hb hw₁ fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
      obtain ⟨-, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hl) hw₂
        fun _ _ _ hi hget hrd hwr hok => hok.write_new hrd hwr
          (fun hvis _ => absurd (hC₁.vis_m149A hi hget hrd hvis) (by simp [Value.isCycleEntry]))
          (fun _ _ _ hdo => False.elim hdo)
          (fun _ _ _ _ _ _ _ _ hnb => by
            cases vis_l with
            | false => exact absurd (Value.bare_cyclicMutLoan_m149A.mpr rfl) hnb
            | true => exact Value.safeEnd_fml_m149A _ _)
  | resBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial)
        (fun hnb hb => hnb (Value.bare_resBorrow_m149A.mpr (Value.bare_resBorrow_m149A.mp hb)))
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hd hdisj hsrc hout hseq hvb hvb' hβ hvis hvl hvl' hvl'' hw₁ hw₂ =>
      subst hvb hvb' hβ hvis hvl hvl' hvl''
      have hA₁ := hA.envWrite hl hw₁ fun _ _ _ hi hget hrd hwr hok => hok.write_new hrd hwr
        (fun hv _ => hF.vis_dead_m149A hlive hi hget hrd hv (by simp [Value.initLfts]) hd)
        (fun _ _ _ hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
        (fun _ _ _ _ _ _ _ _ hnb => by
          cases vis with
          | false => exact absurd (Value.bare_resLoan_m149A.mpr rfl) hnb
          | true =>
              cases res_l with
              | true => exact Value.safeEnd_arl_m149A _ _ _ _ _ _
              | false =>
                  cases β_l with
                  | none => exact Value.safeEnd_fml_m149A _ _
                  | some β => exact Value.safeEnd_mutLoan_m149A _ _ _ _ _)
      obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hl hw₁ fun _ _ hold _ =>
        (frozen_dead_m149A hlive (by simp [Value.initLfts]) hold hd).elim
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hb) hw₂
        fun _ _ _ hi hget hrd hwr hok => hok.write_new hrd hwr
          (fun hv _ => hF₁.vis_dead_m149A hlive hi hget hrd hv (by simp [Value.initLfts]) hd)
          (fun _ _ _ _ => by
            cases res_b with
            | true => exact ⟨trivial, (fun _ _ he => by cases he)⟩
            | false => exact ⟨trivial, (fun _ _ he => by cases he)⟩)
          (fun _ _ _ _ _ _ _ _ hnb => by
            cases res_b with
            | false => exact absurd (Value.bare_resBorrow_m149A.mpr rfl) hnb
            | true => exact Value.safeEnd_arb_m149A _ _ _ _ _)
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl hrv hd hvb hvb' hwv hβ hvis hvl hvl' hvl'' hw =>
      subst hvb hvb' hβ hvis hvl hvl' hvl''
      exact hA.envWrite hl hw fun _ _ _ hi hget hrd hwr hok => hok.write_new hrd hwr
        (fun hv _ => hF.vis_dead_m149A hlive hi hget hrd hv (by simp [Value.initLfts]) hd)
        (fun _ _ _ hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
        (fun _ _ _ _ _ _ _ _ hnb => by
          cases vis with
          | false => exact absurd (Value.bare_resLoan_m149A.mpr rfl) hnb
          | true =>
              cases res_l with
              | true => exact Value.safeEnd_arl_m149A _ _ _ _ _ _
              | false =>
                  cases β_l with
                  | none => exact Value.safeEnd_fml_m149A _ _
                  | some β => exact Value.safeEnd_cyclicResLoan_m149A _ _ _ _ _ _ _)
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj hsrc hout hseq hw₁ hw₂ =>
      have hA₁ := hA.envWrite hl hw₁ fun _ _ _ _ _ hrd hwr hok => hok.write_new hrd hwr
        (fun _ hx => by
          rcases hx with ⟨e, c, hc⟩ | ⟨_, _, _, _, _, _, he⟩
          · simp [Value.visibleChildAt] at hc
          · cases he)
        (fun _ _ _ hdo => ⟨hdo, (fun _ _ he => by cases he)⟩)
        (fun _ _ _ _ _ _ _ _ hnb => by
          cases vis with
          | false => exact absurd (Value.bare_cyclicResLoan_m149A.mpr rfl) hnb
          | true => exact Value.safeEnd_mutLoan_m149A _ _ _ _ _)
      obtain ⟨-, hC₁⟩ := hF.envWrite_cycleFree hC hl hw₁ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          cases vis with
          | false => simpa [Value.toBC, Value.initLfts] using hx
          | true =>
              simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes]
                at hx ⊢
              tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hb) hw₂
        fun _ _ _ hi hget hrd hwr hok => hok.write_new hrd hwr
          (fun hv _ => absurd (hC₁.vis_m149A hi hget hrd hv) (by simp [Value.isCycleEntry]))
          (fun _ _ _ _ => ⟨trivial, (fun _ _ he => by cases he)⟩)
          (fun _ _ _ _ _ _ _ _ hnb => absurd trivial hnb)
  | @cyclicResBorrowMutReturn π_l π_src Pi_b vis ℓ Α_c β₀ β_l β_b β'_l τ_f τ_b_0 τ_b τ_p τs τs'
      v_c v'_c v_p v_f v'_f v_src P_src Α_l hl hrv hd hwv hseq₁ hsrc hout hseq₂ hβ hv hw =>
      subst hv
      exact hA.envWrite hl hw fun _ _ _ hi hget hrd hwr hok => hok.write_new hrd hwr
        (fun hv _ => hF.vis_dead_m149A hlive hi hget hrd hv (by simp [Value.initLfts]) hd)
        (fun _ _ _ hdo => (dead_not_mem_m149A hG (α := β₀) hdo hd).elim)
        (fun _ _ _ _ _ _ _ _ hnb => by
          cases vis with
          | false => exact absurd (Value.bare_cyclicResLoan_m149A.mpr rfl) hnb
          | true => exact Value.safeEnd_fml_m149A _ _)
  | cyclicResBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial)
        (fun hnb => absurd trivial hnb)
  | activatedResBorrow hr hα hβ hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leaf hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_same hrd hwr
        ⟨(fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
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
            | false => exact hp)⟩
  | activatedResLoan hr hα hβ hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_same hrd hwr
        ⟨(fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
          (fun _ _ hs => by simp [Value.StructAlong] at hs),
          (fun _ _ _ _ _ _ he => by
            cases he
            exact ⟨_, _, _, _, _, rfl⟩),
          (fun _ _ he => by cases he), (fun _ _ _ _ _ _ he => by cases he), fun hb => hb,
          fun _ hd => hd, fun _ hp => hp⟩
  | enlargeCyclicSets he => exact hA.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he)

/-- **The runtime phase of `Reorg-EndLifetimes` keeps `outer_anchor`** against any target set
    `G` live in the step context (the form that feeds `Call.Env.OuterFrz` at every depth). -/
theorem ReorgEnd.anchOK_m149A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γf Ξ : BC.LftCtx}
    {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env}
    (hsteps : ReorgEnd D Δ Ξ Ω Ω') (hF : Env.OuterFramesFrozen Γf Ω) (hC : Ω.OuterCycleFree)
    (hlive : ∀ a ∈ Γf.frozen, BC.LftLive Ξ a) (hG : ∀ a ∈ G, BC.LftLive Ξ a)
    (hA : Env.AnchOKAll_m149A G H Ω) : Env.AnchOKAll_m149A G H Ω' := by
  have key : Env.AnchOKAll_m149A G H Ω' ∧ Env.OuterFramesFrozen Γf Ω' ∧ Ω'.OuterCycleFree := by
    induction hsteps with
    | refl => exact ⟨hA, hF, hC⟩
    | tail _ hstep ih =>
        obtain ⟨hA₁, hF₁, hC₁⟩ := ih
        obtain ⟨hF₂, hC₂⟩ := hstep.outerFramesFrozen_of_live hF₁ hC₁ hlive
        exact ⟨hstep.anchOK_m149A hF₁ hC₁ hlive hG hA₁, hF₂, hC₂⟩
  exact key.1

/-! ### The lifetime-ending sub-phase `Env.EndLifetimes` -/

section EndLifetimes

variable {D : BC.DeclCtx}

theorem Value.EndLifetimes.inv_arl_m149A {Ξ : BC.LftCtx} {r c' : Value} {a β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty}
    (h : r.EndLifetimes D Ξ (.activatedResLoan a τ_p τ_c β τ_f c')) :
    ∃ τ_p' τ_c' τ_f' c, r = .activatedResLoan a τ_p' τ_c' β τ_f' c ∧ c.EndLifetimes D Ξ c' := by
  cases h with
  | activatedResLoan h1 h2 _ _ _ hc =>
      subst h1
      cases h2
      exact ⟨_, _, _, _, rfl, hc⟩
  | _ => simp_all

theorem Value.EndLifetimes.inv_fml_m149A {Ξ : BC.LftCtx} {r u' : Value} {γ : Option Lifetime}
    (h : r.EndLifetimes D Ξ (.fakeMutLoan γ u')) :
    ∃ u, r = .fakeMutLoan γ u ∧ u.EndLifetimes D Ξ u' := by
  cases h with
  | fakeMutLoan h1 h2 hc =>
      subst h1
      cases h2
      exact ⟨_, rfl, hc⟩
  | _ => simp_all

theorem Value.EndLifetimes.inv_mb_m149A {Ξ : BC.LftCtx} {r w' : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (h : r.EndLifetimes D Ξ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ τ_p_0' τ_p' w, r = .mutBorrow ℓ α₀ α τ_p_0' τ_p' w := by
  cases h with
  | mutBorrow h1 h2 =>
      subst h1
      cases h2
      exact ⟨_, _, _, rfl⟩
  | _ => simp_all

theorem Value.EndLifetimes.directOK_m149A {Ξ : BC.LftCtx} {r r' : Value}
    (h : r.EndLifetimes D Ξ r') (G : Finset Lifetime) (hd : r.DirectOK_m149A G) :
    r'.DirectOK_m149A G := by
  cases h with
  | lit | var | mutLoan | cyclicMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrowNone
  | deadShrBorrowSome | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | box | botNone | botSome | tuple | mutBorrow
  | deadMutBorrowNone | deadMutBorrowSome | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | adt | cons | fnPtr | ifThenElse =>
      subst_vars
      exact hd

theorem Value.EndLifetimes.bare_back_m149A {Ξ : BC.LftCtx} {r r' : Value}
    (h : r.EndLifetimes D Ξ r') (hb : r'.BareWriteSite_m147D) : r.BareWriteSite_m147D := by
  cases h with
  | lit | var | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrowNone
  | deadShrBorrowSome | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | box | botNone | botSome | tuple | mutBorrow
  | deadMutBorrowNone | deadMutBorrowSome | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | adt | cons | fnPtr | ifThenElse =>
      subst_vars
      exact hb
  | mutLoan =>
      subst_vars
      rw [Value.bare_mutLoan_m149A] at hb ⊢
      exact hb
  | cyclicMutLoan =>
      subst_vars
      rw [Value.bare_cyclicMutLoan_m149A] at hb ⊢
      exact hb
  | resBorrow =>
      subst_vars
      rw [Value.bare_resBorrow_m149A] at hb ⊢
      exact hb
  | resLoan =>
      subst_vars
      rw [Value.bare_resLoan_m149A] at hb ⊢
      exact hb
  | cyclicResLoan =>
      subst_vars
      rw [Value.bare_cyclicResLoan_m149A] at hb ⊢
      exact hb

theorem Value.EndLifetimes.pinBlocks_m149A {Ξ : BC.LftCtx} {r r' : Value}
    (h : r.EndLifetimes D Ξ r') (H : Lifetime → Prop) (hb : r.PinBlocks H) : r'.PinBlocks H := by
  cases h with
  | lit | var | mutLoan | cyclicMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrowNone
  | deadShrBorrowSome | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | cyclicResLoan | box | botNone | botSome | tuple | mutBorrow
  | deadMutBorrowNone | deadMutBorrowSome | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | adt | cons | fnPtr | ifThenElse =>
      subst_vars
      exact hb
  | @resLoan v v' v_c v'_c res =>
      subst_vars
      cases res with
      | true => exact hb
      | false => exact hb

theorem Value.EndLifetimes.structAlong_back_m149A {Ξ : BC.LftCtx} {r r' : Value}
    {R : PathElems} (h : r.EndLifetimes D Ξ r') (hs : r'.StructAlong R) : r.StructAlong R :=
  Value.StructAlong.of_visibleAlong_m146D
    ((Value.EndLifetimes.visibleAlong_iff h).mpr (Value.StructAlong.visibleAlong_m146D hs))
    (Value.StructAlong.edges_m146D hs)

/-- **`Value.EndLifetimes` keeps `outer_anchor` on a root**: it keeps every node kind, every
    initial lifetime, every visible path and every pin blocker. -/
theorem Value.AnchOK_m149A.endLifetimes {Ξ : BC.LftCtx} {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {root root' : Value} (h : root.AnchOK_m149A G H)
    (hend : root.EndLifetimes D Ξ root') : root'.AnchOK_m149A G H := by
  have anch : ∀ {Q c'}, root'.AnchorAt_m149A Q c' →
      ∃ c, root.AnchorAt_m149A Q c ∧ c.EndLifetimes D Ξ c' := by
    intro Q c' hA
    obtain ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ := hA
    obtain ⟨r, hr, hre⟩ := hend.read_right hrK
    obtain ⟨τ_p', τ_c', τ_f', c, rfl, hc⟩ := Value.EndLifetimes.inv_arl_m149A hre
    exact ⟨c, ⟨(Value.EndLifetimes.visibleAlong_iff hend).mpr hvis, a, τ_p', τ_c', β, τ_f', hr⟩,
      hc⟩
  have key : ∀ {Q γ v' R n'}, root'.AnchorAt_m149A Q (.fakeMutLoan γ v') → v'.StructAlong R →
      Read v' R n' → ∃ v n, root.AnchorAt_m149A Q (.fakeMutLoan γ v) ∧ v.StructAlong R ∧
        Read v R n ∧ n.EndLifetimes D Ξ n' := by
    intro Q γ v' R n' hA hR hn
    obtain ⟨c, hA₀, hc⟩ := anch hA
    obtain ⟨v, rfl, hv⟩ := Value.EndLifetimes.inv_fml_m149A hc
    obtain ⟨n, hn₀, hne⟩ := hv.read_right hn
    exact ⟨v, n, hA₀, Value.EndLifetimes.structAlong_back_m149A hv hR, hn₀, hne⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Q c' hA
    obtain ⟨c, hA₀, hc⟩ := anch hA
    exact hc.directOK_m149A G (h.direct Q c hA₀)
  · intro Q γ v' R n' hA hR hn hb
    obtain ⟨v, n, hA₀, hR₀, hn₀, hne⟩ := key hA hR hn
    exact h.clean Q γ v R n hA₀ hR₀ hn₀ (hne.bare_back_m149A hb)
  · intro Q γ v' R ℓ α₀ α τ_p_0 τ_p w hA hR hn hpin
    obtain ⟨v, n, hA₀, hR₀, hn₀, hne⟩ := key hA hR hn
    obtain ⟨τ_p_0', τ_p', w₀, rfl⟩ := Value.EndLifetimes.inv_mb_m149A hne
    refine h.mb Q γ v R ℓ α₀ α τ_p_0' τ_p' w₀ hA₀ hR₀ hn₀ ?_
    intro P₁ e P₂ y hP hy hbk
    obtain ⟨y', hy', hye⟩ := Value.EndLifetimes.read_left hend hy
    exact hpin P₁ e P₂ y' hP hy' (hye.pinBlocks_m149A _ hbk)

/-- **`Env.EndLifetimes` keeps `outer_anchor`** (the lifetime-ending sub-phase of the End). -/
theorem Env.AnchOKAll_m149A.endLifetimes {Γ : BC.LftCtx} {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env} (h : Env.AnchOKAll_m149A G H Ω)
    (hend : Env.EndLifetimes D Γ Ω Ω') : Env.AnchOKAll_m149A G H Ω' := by
  intro i x root' hi hget'
  have hi' : Ω.curFrame.bindings.length ≤ i := by
    rw [Env.curFrame_bindings_length_of_frames hend.1]
    exact hi
  have hr := List.Forall₂.getElem?_rel hend.2 i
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
      exact (h i x root hi' hg).endLifetimes hv

/-- `Env.EndLifetimes` keeps `chain`: it drops only anchor pairs with a dead anchor, and a hidden
    anchor is live in `Γ^Ω`. -/
theorem Env.EndLifetimes.chain_eq_m149A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') (α₀ : Lifetime) : Ω'.chain α₀ = Ω.chain α₀ := by
  have hs : Env.ChainStep Ω' = Env.ChainStep Ω := by
    funext a b
    apply propext
    simp only [Env.ChainStep, h.mem_anchors, h.mem_hidden]
    constructor
    · rintro ⟨⟨hab, -⟩, ha⟩
      exact ⟨hab, ha⟩
    · rintro ⟨hab, ha⟩
      exact ⟨⟨hab, (Env.hctx_live_mem_iff Γ Ω a).2 (.inr ha)⟩, ha⟩
  ext ζ
  rw [Env.mem_chain, Env.mem_chain, hs]

end EndLifetimes

/-! ### The conjunct `outer_anchor` (`Env.OuterAnch_m148I`) -/

/-- The pin predicate of `Env.PinnablePath` in `Ω`. -/
noncomputable def Env.anchPin_m149A (Ω : Env) : Lifetime → Lifetime → Prop :=
  fun α₀ η => η = α₀ ∨ η ∈ Ω.chain α₀

theorem Value.anchChildOk_congr_m149A {S S' : Lifetime → Prop} (hS : ∀ a, S a ↔ S' a)
    (c : Value) : c.AnchChildOk_m148I S ↔ c.AnchChildOk_m148I S' := by
  cases c with
  | mutLoan _ _ α₀ => exact hS α₀
  | virtualMutLoan α₀ => exact hS α₀
  | resLoan _ _ α₀ => exact hS α₀
  | cyclicResLoan _ _ _ β₀ => exact hS β₀
  | cyclicMutLoan => exact Iff.rfl
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan
  | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | box | adt
  | fnPtr | ifThenElse | bot | deadMutBorrow | deadShrBorrow => exact Iff.rfl

/-- `outer_anchor` read per root. -/
theorem Env.OuterAnch_m148I.toAnchOK_m149A {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnch_m148I Γ Ω) :
    Env.AnchOKAll_m149A (Γ.frozen ∪ Env.frz Γ Ω) (Env.anchPin_m149A Ω) Ω := by
  intro i x root hi hget
  refine ⟨?_, ?_, ?_⟩
  · intro Q c ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩
    exact (Value.anchChildOk_congr_m149A (fun _ => Finset.mem_union.symm) c).mp
      (h.child i x root Q a τ_p₁ τ_c₁ β τ_f c hi hget hvis hrK)
  · intro Q γ v R n ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ hR hn
    exact h.clean i x root Q R a τ_p₁ τ_c₁ β τ_f γ v n hi hget hvis hrK hR hn
  · intro Q γ v R ℓ α₀ α τ_p_0 τ_p w ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ hR hn hpin
    exact Finset.mem_union.mpr (h.mb i x root Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hi
      hget hvis hrK hR hn ⟨x, root, hget, hpin⟩)

/-- Per root back to `outer_anchor`. -/
theorem Env.AnchOKAll_m149A.toOuterAnch_m148I {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.AnchOKAll_m149A (Γ.frozen ∪ Env.frz Γ Ω) (Env.anchPin_m149A Ω) Ω) :
    Env.OuterAnch_m148I Γ Ω := by
  refine ⟨?_, ?_, ?_⟩
  · intro i x root Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hi hget hvis hrK hR hrM hpin
    obtain ⟨x', root', hb', hal⟩ := hpin
    rw [hget] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    exact Finset.mem_union.mp ((h i x root hi hget).mb Q γ v R ℓ α₀ α τ_p_0 τ_p w
      ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ hR hrM hal)
  · intro i x root Q a τ_p₁ τ_c₁ β τ_f c hi hget hvis hrK
    exact (Value.anchChildOk_congr_m149A (fun _ => Finset.mem_union) c).mp
      ((h i x root hi hget).direct Q c ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩)
  · intro i x root Q R a τ_p₁ τ_c₁ β τ_f γ v n hi hget hvis hrK hR hn
    exact (h i x root hi hget).clean Q γ v R n ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ hR hn

/-- **`outer_anchor` at the exit of the runtime phase of `Reorg-EndLifetimes`** (twin of
    `Env.OuterFrozen.reorgEnd_exit_cycleFree`): with `outer_frozen` and `closed_cycles` at the
    phase's start, the steps keep `Γ^Ω`, hence the target set and the pin predicate. -/
theorem Env.OuterAnch_m148I.reorgEnd_exit_m149A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (h : Env.OuterAnch_m148I Γ Ω) (hof : Env.OuterFrozen Γ Ω) (hclosed : Ω.ClosedCycles)
    (hsteps : ReorgEnd D Δ Ξ Ω Ω')
    (hΞ : ∀ a, a ∈ (Γ.kill Alpha).live ∨ a ∈ Ω.hidden → BC.LftLive Ξ a) :
    Env.OuterAnch_m148I Γ Ω' := by
  set F := (Env.hctx Γ Ω).frozen
  have hG : ∀ a ∈ Γ.frozen ∪ Env.frz Γ Ω, BC.LftLive Ξ a := by
    intro a ha
    rcases Finset.mem_union.mp ha with hf | hf
    · exact hΞ a (.inl (hgroup.frozen_live hf))
    · exact hΞ a (.inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hf)))
  have hA := ReorgEnd.anchOK_m149A (Γf := Env.frozenCtx F) hsteps (fun x v hm => hof x v hm)
    hclosed.outerCycleFree hG hG h.toAnchOK_m149A
  have hfrz : Env.frz Γ Ω' = Env.frz Γ Ω := Env.frz_congr_m146D (ReorgEnd.anchors_iff hsteps)
  have hpin : Env.anchPin_m149A Ω' = Env.anchPin_m149A Ω := by
    funext α₀ η
    simp only [Env.anchPin_m149A,
      Env.chain_congr_perm (ReorgEnd.hidden_iff hsteps) (ReorgEnd.anchors_iff hsteps) α₀]
  apply Env.AnchOKAll_m149A.toOuterAnch_m148I
  rw [hfrz, hpin]
  exact hA

/-- **`outer_anchor` across the lifetime-ending sub-phase `Env.EndLifetimes`** (in its own
    context: it keeps `Γ^Ω`, `Env.EndLifetimes.hctx_eq`, and `chain`). -/
theorem Env.OuterAnch_m148I.endLifetimes_m149A {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterAnch_m148I Γ Ω) (hend : Env.EndLifetimes D Γ Ω Ω') :
    Env.OuterAnch_m148I Γ Ω' := by
  have hA := h.toAnchOK_m149A.endLifetimes hend
  have hG : Γ.frozen ∪ Env.frz Γ Ω' = Γ.frozen ∪ Env.frz Γ Ω :=
    congrArg BC.LftCtx.frozen hend.hctx_eq
  have hpin : Env.anchPin_m149A Ω' = Env.anchPin_m149A Ω := by
    funext α₀ η
    simp only [Env.anchPin_m149A, hend.chain_eq_m149A α₀]
  apply Env.AnchOKAll_m149A.toOuterAnch_m148I
  rw [hG, hpin]
  exact hA

end BorrowCheck.LLBCA

end
