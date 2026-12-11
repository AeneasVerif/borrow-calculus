module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchExit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchPeel
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchCyclic

@[expose] public section

/-!
# `outer_anchor` across `Reorg-EndLifetimes`, on the peeled roots (round m160A)

The stored conjunct `Env.OuterAnchStoredP_m155I` reads the per-root form on the peeled root
(`Value.peelW_m155I`). This file restates round m149A's per-rule preservation
(`DirectReorgEnd.anchOK_m149A`, `Core/OuterAnchExit.lean`) on the peeled roots: m149A's per-root
predicate `Value.AnchOK_m149A` is read on `root.peelW_m155I` (`Env.AnchOKAllP_m160A`), and each
write of a rule goes through m158I's write adapter (`Write.peelW_m158I`: a write of the root is a
write of the peeled root at the stripped path) in front of m149A's three value lemmas
(`Value.AnchOK_m149A.write_leaf` / `write_same` / `write_new`; m158I, Checkpoint 3):
* `write_leafP_m160A`, `write_newP_m160A`: the side conditions are read on the unpeeled nodes;
  the written node is not a wrapper wherever it matters (a leaf; the new node of a give-back), and
  the overwritten node's facts transport for any node (`Value.bare_of_peelW_m160A`,
  `Value.anchChildOk_of_peelW_m155I`); the visibility premise reads the unpeeled path (the
  adapter's third component), where `outer_frozen` excludes the rule;
* `write_sameP_m160A`: the peels of the old and new node have the same shape (the four resets
  that keep a child);
* `write_peelEqP_m160A`: the reset of a shared loan's lifetime is the identity on the peeled root.
The lifetime-ending sub-phase relates the peels (`Value.EndLifetimes.peelW_m160A`). (C2) on the
peeled root is in `Core/OuterAnchPhase.lean` (`Env.anchCleanP_root_m160A`).
-/

namespace BorrowCheck.LLBCA

/-! ### Node facts across the peel -/

/-- A node that is neither a shared loan nor a conditional. -/
def Value.NotWrap_m160A (x : Value) : Prop :=
  (∀ vis ℓ α w, x ≠ .shrLoan vis ℓ α w) ∧ (∀ s b w τ₀ τ, x ≠ .ifThenElse s b w τ₀ τ)

theorem Value.NotWrap_m160A.fml (γ : Option Lifetime) (v : Value) :
    (Value.fakeMutLoan γ v).NotWrap_m160A :=
  ⟨(fun _ _ _ _ he => by cases he), fun _ _ _ _ _ he => by cases he⟩

theorem Value.NotWrap_m160A.arl (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
    (τ_f : BC.Ty) (c : Value) : (Value.activatedResLoan a τ_p τ_c β τ_f c).NotWrap_m160A :=
  ⟨(fun _ _ _ _ he => by cases he), fun _ _ _ _ _ he => by cases he⟩

theorem Value.NotWrap_m160A.arb (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
    (τ_f : BC.Ty) (v : Value) : (Value.activatedResBorrow α τ_p β τ_f v).NotWrap_m160A :=
  ⟨(fun _ _ _ _ he => by cases he), fun _ _ _ _ _ he => by cases he⟩

theorem Value.NotWrap_m160A.mutLoan (vis : Bool) (ℓ : LoanId) (α₀ α : Lifetime) (τ_f : BC.Ty)
    (τs : List BC.Ty) : (Value.mutLoan vis ℓ α₀ α τ_f τs).NotWrap_m160A :=
  ⟨(fun _ _ _ _ he => by cases he), fun _ _ _ _ _ he => by cases he⟩

theorem Value.NotWrap_m160A.cyclicResLoan (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
    (β₀ β : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty) (v : Value) :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v).NotWrap_m160A :=
  ⟨(fun _ _ _ _ he => by cases he), fun _ _ _ _ _ he => by cases he⟩

/-- A bare-write site is not a wrapper, and its peel is one. -/
theorem Value.bare_of_peelW_m160A {x : Value} (h : x.BareWriteSite_m147D) :
    x.peelW_m155I.BareWriteSite_m147D := by
  cases x with
  | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow => exact h
  | resLoan rsv ℓ α₀ α p w vis β₀ β f ts =>
      cases vis with
      | false => simp [Value.peelW_m155I, Value.BareWriteSite_m147D]
      | true => simp [Value.BareWriteSite_m147D] at h
  | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
      cases vis with
      | false => simp [Value.peelW_m155I, Value.BareWriteSite_m147D]
      | true => simp [Value.BareWriteSite_m147D] at h
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | activatedResLoan | box | adt | bot | fnPtr | ifThenElse | variants =>
      simp [Value.BareWriteSite_m147D] at h

/-- The peel of a node that is not a wrapper is a bare-write site only if the node is. -/
theorem Value.bare_peelW_back_m160A {x : Value} (hx : x.NotWrap_m160A)
    (h : x.peelW_m155I.BareWriteSite_m147D) : x.BareWriteSite_m147D := by
  cases x with
  | shrLoan vis ℓ α w => exact absurd rfl (hx.left vis ℓ α w)
  | ifThenElse s b w τ₀ τ => exact absurd rfl (hx.right s b w τ₀ τ)
  | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow => exact h
  | resLoan rsv ℓ α₀ α p w vis β₀ β f ts =>
      cases vis with
      | false => simp [Value.BareWriteSite_m147D]
      | true => simp [Value.peelW_m155I, Value.BareWriteSite_m147D] at h
  | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
      cases vis with
      | false => simp [Value.BareWriteSite_m147D]
      | true => simp [Value.peelW_m155I, Value.BareWriteSite_m147D] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.BareWriteSite_m147D] at h
      | some w => simp [Value.peelW_m155I, Value.BareWriteSite_m147D] at h
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.BareWriteSite_m147D] at h
      | some w => simp [Value.peelW_m155I, Value.BareWriteSite_m147D] at h
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.BareWriteSite_m147D] at h
      | some w => simp [Value.peelW_m155I, Value.BareWriteSite_m147D] at h
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | shrBorrow | activatedResBorrow | activatedResLoan | box | adt | fnPtr
  | variants =>
      simp [Value.peelW_m155I, Value.BareWriteSite_m147D] at h

/-- A visible child or an activated reserved loan in the peel of a node comes from one in the
    node (a wrapper has a visible child). -/
theorem Value.visOrArl_of_peelW_m160A {nt : Value}
    (h : (∃ e c, nt.peelW_m155I.visibleChildAt e = some c) ∨
      ∃ a τ_p₁ τ_c₁ β τ_f c, nt.peelW_m155I = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c) :
    (∃ e c, nt.visibleChildAt e = some c) ∨
      ∃ a τ_p₁ τ_c₁ β τ_f c, nt = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c := by
  by_cases hw : (∃ vis ℓ α w, nt = .shrLoan vis ℓ α w) ∨ ∃ s b w τ₀ τ, nt = .ifThenElse s b w τ₀ τ
  · left
    rcases hw with ⟨vis, ℓ, α, w, rfl⟩ | ⟨s, b, w, τ₀, τ, rfl⟩
    · exact ⟨.loan, w, rfl⟩
    · exact ⟨.ifThenElse, w, rfl⟩
  · have hsl : ∀ vis ℓ α w, nt ≠ .shrLoan vis ℓ α w :=
      fun vis ℓ α w he => hw (.inl ⟨vis, ℓ, α, w, he⟩)
    have hite : ∀ s b w τ₀ τ, nt ≠ .ifThenElse s b w τ₀ τ :=
      fun s b w τ₀ τ he => hw (.inr ⟨s, b, w, τ₀, τ, he⟩)
    rcases h with ⟨e, c, hc⟩ | ⟨a, τ_p₁, τ_c₁, β, τ_f, c, he⟩
    · obtain ⟨c₀, hc₀, -, -⟩ := Value.visibleChildAt_peelW_back_m160A hsl hite hc
      exact .inl ⟨e, c₀, hc₀⟩
    · obtain ⟨c₀, rfl, -⟩ := (Value.peelW_inv_m160A hsl hite).left a τ_p₁ τ_c₁ β τ_f c he
      exact .inr ⟨a, τ_p₁, τ_c₁, β, τ_f, c₀, rfl⟩

/-- A structural first step of the peel of a node that is not a wrapper is a structural first
    step of the node. -/
theorem Value.structAlong_peelW_head_m160A {nt : Value} (hx : nt.NotWrap_m160A) {e : PathElem}
    {P : PathElems} (h : nt.peelW_m155I.StructAlong (e :: P)) : nt.StructAlong [e] := by
  cases nt with
  | shrLoan vis ℓ α w => exact absurd rfl (hx.left vis ℓ α w)
  | ifThenElse s b w τ₀ τ => exact absurd rfl (hx.right s b w τ₀ τ)
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.peelW_m155I, Value.StructAlong, Values.peelW_getElem?_m155I,
            Option.map_eq_some_iff] at h
          obtain ⟨-, ⟨c, hc, -⟩, -⟩ := h
          exact ⟨c, hc, trivial⟩
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.peelW_m155I, Value.StructAlong] at h
  | adt T n cons αs ts vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.peelW_m155I, Value.StructAlong, Values.peelW_getElem?_m155I,
                Option.map_eq_some_iff] at h
              obtain ⟨-, ⟨c, hc, -⟩, -⟩ := h
              exact ⟨c, hc, trivial⟩
          | var | deref | loan | cycle | bot | ifThenElse =>
              simp [Value.peelW_m155I, Value.StructAlong] at h
      | false => simp [Value.peelW_m155I, Value.StructAlong] at h
  | variants T n ts vs V =>
      cases e with
      | field i =>
          simp only [Value.peelW_m155I] at h
          exact absurd h (by simp [Value.StructAlong])
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.peelW_m155I, Value.StructAlong] at h
  | box w =>
      cases e with
      | deref => exact trivial
      | var | field | loan | cycle | bot | ifThenElse =>
          simp [Value.peelW_m155I, Value.StructAlong] at h
  | mutBorrow ℓ α₀ α p₀ p w =>
      cases e with
      | deref => exact trivial
      | var | field | loan | cycle | bot | ifThenElse =>
          simp [Value.peelW_m155I, Value.StructAlong] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.StructAlong] at h
      | some w => simp [Value.peelW_m155I, Value.StructAlong] at h
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.StructAlong] at h
      | some w => simp [Value.peelW_m155I, Value.StructAlong] at h
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.StructAlong] at h
      | some w => simp [Value.peelW_m155I, Value.StructAlong] at h
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | fnPtr =>
      simp [Value.peelW_m155I, Value.StructAlong] at h

/-! ### The three adapters (m158I) -/

/-- **A leaf write keeps m149A's per-root form on the peeled root.** -/
theorem Value.AnchOK_m149A.write_leafP_m160A {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {root out old nt : Value} {W : PathElems}
    (h : root.peelW_m155I.AnchOK_m149A G H) (hr : Read root W old) (hw : Write root W nt out)
    (hv : ∀ e, nt.visibleChildAt e = none)
    (ha : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hd : old.DirectOK_m149A G → nt.DirectOK_m149A G)
    (hb : ¬ old.BareWriteSite_m147D → ¬ nt.BareWriteSite_m147D) :
    out.peelW_m155I.AnchOK_m149A G H := by
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  obtain ⟨hsl, hite⟩ := Value.leaf_not_wrapper_m160A hv
  obtain ⟨harl', -, -, hdir'⟩ := Value.head_peelW_m160A hsl hite
  exact h.write_leaf (hr' old hr) hw' (Value.leaf_peelW_vis_m160A hv) (harl' ha)
    (fun hdo => hdir' _ (hd (Value.anchChildOk_of_peelW_m155I hdo)))
    (fun hnb hb' => hb (fun hob => hnb (Value.bare_of_peelW_m160A hob))
      (Value.bare_peelW_back_m160A ⟨hsl, hite⟩ hb'))

/-- **A write of a node whose peel has the shape of the overwritten one's peel.** -/
theorem Value.AnchOK_m149A.write_sameP_m160A {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {root out old nt : Value} {W : PathElems}
    (h : root.peelW_m155I.AnchOK_m149A G H) (hr : Read root W old) (hw : Write root W nt out)
    (hs : old.peelW_m155I.SameShape_m149A nt.peelW_m155I) :
    out.peelW_m155I.AnchOK_m149A G H := by
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  exact h.write_same (hr' old hr) hw' hs

/-- **A write of a node with the peel of the overwritten one** is the identity on the peeled
    root. -/
theorem Value.AnchOK_m149A.write_peelEqP_m160A {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {root out old nt : Value} {W : PathElems}
    (h : root.peelW_m155I.AnchOK_m149A G H) (hr : Read root W old) (hw : Write root W nt out)
    (he : nt.peelW_m155I = old.peelW_m155I) : out.peelW_m155I.AnchOK_m149A G H := by
  rw [hw.peelW_eq_m155I hr he]
  exact h

/-- **A write of a new node keeps m149A's per-root form on the peeled root**, with the three
    side conditions of `Value.AnchOK_m149A.write_new` read on the unpeeled nodes, independently
    of the position (every rule discharges them so), and the new node not a wrapper where it is
    inspected. -/
theorem Value.AnchOK_m149A.write_newP_m160A {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {root out old nt : Value} {W : PathElems}
    (h : root.peelW_m155I.AnchOK_m149A G H) (hr : Read root W old) (hw : Write root W nt out)
    (hVis : root.VisibleAlong W → ((∃ e c, nt.visibleChildAt e = some c) ∨
      (∃ a τ_p₁ τ_c₁ β τ_f c, nt = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) → False)
    (hDir : old.DirectOK_m149A G →
      nt.DirectOK_m149A G ∧ (∀ γ v, nt ≠ .fakeMutLoan γ v) ∧ nt.NotWrap_m160A)
    (hStr : ¬ old.BareWriteSite_m147D → nt.SafeEnd_m149A ∧ nt.NotWrap_m160A) :
    out.peelW_m155I.AnchOK_m149A G H := by
  obtain ⟨W', hw', hr', hv'⟩ := hw.peelW_m158I
  refine h.write_new (hr' old hr) hw'
    (fun hvis hx => hVis (hv' hvis) (Value.visOrArl_of_peelW_m160A hx))
    (fun _ _ _ hdo => ?_) (fun _ _ _ _ _ _ _ _ hnb => ?_)
  · obtain ⟨hd, hf, hsl, hite⟩ := hDir (Value.anchChildOk_of_peelW_m155I hdo)
    obtain ⟨-, hf', -, hdir'⟩ := Value.head_peelW_m160A hsl hite
    exact ⟨hdir' _ hd, hf' hf⟩
  · obtain ⟨⟨hb, hs, hm⟩, hnw⟩ := hStr (fun hob => hnb (Value.bare_of_peelW_m160A hob))
    obtain ⟨-, -, hm', -⟩ := Value.head_peelW_m160A hnw.left hnw.right
    exact ⟨fun hb' => hb (Value.bare_peelW_back_m160A hnw hb'),
      fun e P hsP => hs e [] (Value.structAlong_peelW_head_m160A hnw hsP), hm' hm⟩

/-! ### On the outer named bindings -/

/-- m149A's per-root form on the peel of every named binding of the frames below the current
    one. -/
def Env.AnchOKAllP_m160A (G : Finset Lifetime) (H : Lifetime → Lifetime → Prop) (Ω : Env) :
    Prop :=
  ∀ i x root, Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    root.peelW_m155I.AnchOK_m149A G H

/-- **One write keeps the peeled form** when it keeps it on the written root (twin of
    `Env.AnchOKAll_m149A.envWrite`). -/
theorem Env.AnchOKAllP_m160A.envWrite {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop}
    {Ω Ω' : Env} {π : Path} {old nt : Value}
    (h : Env.AnchOKAllP_m160A G H Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω')
    (hval : ∀ x root out, Ω.curFrame.bindings.length ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x, root) → Read root π.projs old →
      Write root π.projs nt out → root.peelW_m155I.AnchOK_m149A G H →
      out.peelW_m155I.AnchOK_m149A G H) :
    Env.AnchOKAllP_m160A G H Ω' := by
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

/-- The peeled form across `Env.CyclicSetsEq` (twin of `Env.AnchOKAll_m149A.of_cyclicSetsEq`). -/
theorem Env.AnchOKAllP_m160A.of_cyclicSetsEq {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env} (h : Env.AnchOKAllP_m160A G H Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.AnchOKAllP_m160A G H Ω' := by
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
  refine (h i x root hi' hget).of_eraseCyclicSets ?_
  rw [← Value.peelW_eraseCyclicSets_m160A, ← Value.peelW_eraseCyclicSets_m160A, hre]

/-! ### From a binding index on (round m167B, m161I's threshold form)

The per-depth carry of `outer_anchor` (`Call.Env.AnchCarryP_m155I`) reads the per-root form of the
frames below depth `k` only: the named bindings from the index `Call.Env.outOffset (k + 1) Ω` on.
`Env.AnchOKFromP_m167B n` is m149A's per-root form on the peeled roots of the bindings from the
index `n` on, with `n` at or below the current frame (kept by every write). At
`n := Ω.curFrame.bindings.length` it is `Env.AnchOKAllP_m160A`. -/

/-- m149A's per-root form on the peel of every named binding from the index `n` on, `n` at or
    below the current frame. -/
def Env.AnchOKFromP_m167B (n : Nat) (G : Finset Lifetime) (H : Lifetime → Lifetime → Prop)
    (Ω : Env) : Prop :=
  Ω.curFrame.bindings.length ≤ n ∧
    ∀ i x root, n ≤ i → Ω.bindings[i]? = some (.named x, root) →
      root.peelW_m155I.AnchOK_m149A G H

theorem Env.AnchOKAllP_m160A.toFrom_m167B {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop}
    {Ω : Env} (h : Env.AnchOKAllP_m160A G H Ω) :
    Env.AnchOKFromP_m167B Ω.curFrame.bindings.length G H Ω :=
  ⟨le_rfl, h⟩

theorem Env.AnchOKFromP_m167B.toAll {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop}
    {Ω : Env} {n : Nat} (h : Env.AnchOKFromP_m167B n G H Ω)
    (hn : n = Ω.curFrame.bindings.length) : Env.AnchOKAllP_m160A G H Ω := by
  subst hn
  exact h.right

/-- **One write keeps the threshold form** when it keeps the per-root form on the written root
    (twin of `Env.AnchOKAllP_m160A.envWrite`, same premise). -/
theorem Env.AnchOKFromP_m167B.envWrite {n : Nat} {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env} {π : Path} {old nt : Value}
    (h : Env.AnchOKFromP_m167B n G H Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω')
    (hval : ∀ x root out, Ω.curFrame.bindings.length ≤ π.pos →
      Ω.bindings[π.pos]? = some (.named x, root) → Read root π.projs old →
      Write root π.projs nt out → root.peelW_m155I.AnchOK_m149A G H →
      out.peelW_m155I.AnchOK_m149A G H) :
    Env.AnchOKFromP_m167B n G H Ω' := by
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
  refine ⟨by rw [hlen]; exact h.left, fun i x v hi hgi => ?_⟩
  rw [hbind] at hgi
  by_cases hiπ : i = π.pos
  · subst hiπ
    rw [List.getElem?_set_self hπlt] at hgi
    simp only [Option.some.injEq, Prod.mk.injEq] at hgi
    obtain ⟨rfl, rfl⟩ := hgi
    exact hval x root _ (h.left.trans hi) hget hrd hwr (h.right _ x root hi hget)
  · rw [List.getElem?_set_ne (Ne.symm hiπ)] at hgi
    exact h.right i x v hi hgi

/-- The threshold form across `Env.CyclicSetsEq`. -/
theorem Env.AnchOKFromP_m167B.of_cyclicSetsEq {n : Nat} {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env} (h : Env.AnchOKFromP_m167B n G H Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.AnchOKFromP_m167B n G H Ω' := by
  have hlen : ∀ Ω₀ : Env,
      Ω₀.eraseCyclicSets.curFrame.bindings.length = Ω₀.curFrame.bindings.length := by
    intro Ω₀
    rw [Env.eraseCyclicSets_curFrame, Env.eraseCyclicSets_bindings, List.length_map]
  have hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    rw [← hlen Ω, heq, hlen Ω']
  refine ⟨by rw [hcur]; exact h.left, fun i x root' hi hget' => ?_⟩
  have hb := congrArg (fun Ω₀ : Env => Ω₀.bindings[i]?) heq
  simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, hget', Option.map_some] at hb
  obtain ⟨⟨b, root⟩, hget, hbr⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at hbr
  obtain ⟨rfl, hre⟩ := hbr
  refine (h.right i x root hi hget).of_eraseCyclicSets ?_
  rw [← Value.peelW_eraseCyclicSets_m160A, ← Value.peelW_eraseCyclicSets_m160A, hre]

/-! ### The rules -/

set_option maxHeartbeats 1600000 in
/-- **One runtime step of `Reorg-EndLifetimes` keeps m149A's per-root form on the peeled roots
    from any binding index at or below the current frame on** (twin of
    `DirectReorgEnd.anchOK_m149A`, through the three adapters; m161I's
    `DirectReorgEnd.anchOKFromP_m161I`). -/
theorem DirectReorgEnd.anchOKFromP_m167B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γf Ξ : BC.LftCtx}
    {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env} {n : Nat}
    (h : DirectReorgEnd D Δ Ξ Ω Ω') (hF : Env.OuterFramesFrozen Γf Ω) (hC : Ω.OuterCycleFree)
    (hlive : ∀ a ∈ Γf.frozen, BC.LftLive Ξ a) (hG : ∀ a ∈ G, BC.LftLive Ξ a)
    (hA : Env.AnchOKFromP_m167B n G H Ω) : Env.AnchOKFromP_m167B n G H Ω' := by
  cases h with
  | deadMutBorrow hr hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | pinnedMutBorrowReset hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | deadShrBorrow hr hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | shrBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | shrBorrowKill hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | shrLoan hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_peelEqP_m160A hrd hwr
        (by simp only [Value.peelW_m155I])
  | mutBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_sameP_m160A hrd hwr (by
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
      have hA₁ := hA.envWrite hb hw₁ fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
      obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        (frozen_dead_m149A hlive (by simp [Value.initLfts]) hold hd).elim
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hl) hw₂
        fun _ _ _ hi hget hrd hwr hok => hok.write_newP_m160A hrd hwr
          (fun hvis _ => hF₁.vis_dead_m149A hlive hi hget hrd hvis
            (by simp [Value.initLfts]) hd)
          (fun hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
          (fun hnb => by
            cases vis_l with
            | false => exact absurd (Value.bare_mutLoan_m149A.mpr rfl) hnb
            | true => exact ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩)
  | @virtualMutLoan π_l π_src α₀ α α' v v_f v_src τ_f τs Α_l P_src hl hd hα hsrc hout hseq hw =>
      exact hA.envWrite hl hw fun _ _ _ hi hget hrd hwr hok => hok.write_newP_m160A hrd hwr
        (fun hvis _ => hF.vis_dead_m149A hlive hi hget hrd hvis (by simp [Value.initLfts]) hd)
        (fun hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
        (fun _ => ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩)
  | fakeMutLoan hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_sameP_m160A hrd hwr (by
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
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | cyclicMutLoan hr hd hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun hdo => hdo)
        (fun hnb hb => hnb (Value.bare_cyclicMutLoan_m149A.mpr
          (Value.bare_cyclicMutLoan_m149A.mp hb)))
  | mutBorrowCyclic hb hl hd hα hwv hw =>
      exact hA.envWrite hb hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src
      Ω₁ Α_l P_src hb hl hdisj hd hα hw₁ hsrc hout hseq hw₂ =>
      have hA₁ := hA.envWrite hb hw₁ fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
      obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hl) hw₂
        fun _ _ _ hi hget hrd hwr hok => hok.write_newP_m160A hrd hwr
          (fun hvis _ => hF₁.vis_dead_m149A hlive hi hget hrd hvis
            (by simp [Value.initLfts]) hd)
          (fun hdo => (dead_not_mem_m149A hG (α := α₀) hdo hd).elim)
          (fun hnb => by
            cases vis_l with
            | false => exact absurd (Value.bare_mutLoan_m149A.mpr rfl) hnb
            | true => exact ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩)
  | pinnedMutBorrowCyclic hb hl hd hα hwv hw =>
      exact hA.envWrite hb hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₁ hsrc hout hseq hw₂ =>
      have hA₁ := hA.envWrite hb hw₁ fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
      obtain ⟨-, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hl) hw₂
        fun _ _ _ hi hget hrd hwr hok => hok.write_newP_m160A hrd hwr
          (fun hv _ => absurd (hC₁.vis_m149A hi hget hrd hv) (by simp [Value.isCycleEntry]))
          (fun hdo => False.elim hdo)
          (fun hnb => by
            cases vis_l with
            | false => exact absurd (Value.bare_cyclicMutLoan_m149A.mpr rfl) hnb
            | true => exact ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩)
  | resBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial)
        (fun hnb hb => hnb (Value.bare_resBorrow_m149A.mpr (Value.bare_resBorrow_m149A.mp hb)))
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hd hdisj hsrc hout hseq hvb hvb' hβ hvis hvl hvl' hvl'' hw₁ hw₂ =>
      subst hvb hvb' hβ hvis hvl hvl' hvl''
      have hA₁ := hA.envWrite hl hw₁ fun _ _ _ hi hget hrd hwr hok => hok.write_newP_m160A hrd hwr
        (fun hv _ => hF.vis_dead_m149A hlive hi hget hrd hv (by simp [Value.initLfts]) hd)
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
      obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hl hw₁ fun _ _ hold _ =>
        (frozen_dead_m149A hlive (by simp [Value.initLfts]) hold hd).elim
      exact hA₁.envWrite ((hw₁.read_disjoint hdisj).mpr hb) hw₂
        fun _ _ _ hi hget hrd hwr hok => hok.write_newP_m160A hrd hwr
          (fun hv _ => hF₁.vis_dead_m149A hlive hi hget hrd hv (by simp [Value.initLfts]) hd)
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
      exact hA.envWrite hl hw fun _ _ _ hi hget hrd hwr hok => hok.write_newP_m160A hrd hwr
        (fun hv _ => hF.vis_dead_m149A hlive hi hget hrd hv (by simp [Value.initLfts]) hd)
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
      have hA₁ := hA.envWrite hl hw₁ fun _ _ _ _ _ hrd hwr hok => hok.write_newP_m160A hrd hwr
        (fun _ hx => by
          rcases hx with ⟨e, c, hc⟩ | ⟨_, _, _, _, _, _, he⟩
          · simp [Value.visibleChildAt] at hc
          · cases he)
        (fun hdo => ⟨hdo, (fun _ _ he => by cases he), Value.NotWrap_m160A.mutLoan _ _ _ _ _ _⟩)
        (fun hnb => by
          cases vis with
          | false => exact absurd (Value.bare_cyclicResLoan_m149A.mpr rfl) hnb
          | true =>
              exact ⟨Value.safeEnd_mutLoan_m149A _ _ _ _ _,
                Value.NotWrap_m160A.mutLoan _ _ _ _ _ _⟩)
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
        fun _ _ _ hi hget hrd hwr hok => hok.write_newP_m160A hrd hwr
          (fun hv _ => absurd (hC₁.vis_m149A hi hget hrd hv) (by simp [Value.isCycleEntry]))
          (fun _ => ⟨trivial, (fun _ _ he => by cases he),
            (fun _ _ _ _ he => by cases he), fun _ _ _ _ _ he => by cases he⟩)
          (fun hnb => absurd trivial hnb)
  | @cyclicResBorrowMutReturn π_l π_src Pi_b vis ℓ Α_c β₀ β_l β_b β'_l τ_f τ_b_0 τ_b τ_p τs τs'
      v_c v'_c v_p v_f v'_f v_src P_src Α_l hl hrv hd hwv hseq₁ hsrc hout hseq₂ hβ hv hw =>
      subst hv
      exact hA.envWrite hl hw fun _ _ _ hi hget hrd hwr hok => hok.write_newP_m160A hrd hwr
        (fun hv _ => hF.vis_dead_m149A hlive hi hget hrd hv (by simp [Value.initLfts]) hd)
        (fun hdo => (dead_not_mem_m149A hG (α := β₀) hdo hd).elim)
        (fun hnb => by
          cases vis with
          | false => exact absurd (Value.bare_cyclicResLoan_m149A.mpr rfl) hnb
          | true => exact ⟨Value.safeEnd_fml_m149A _ _, Value.NotWrap_m160A.fml _ _⟩)
  | cyclicResBorrowKeep hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial)
        (fun hnb => absurd trivial hnb)
  | activatedResBorrow hr hα hβ hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_leafP_m160A hrd hwr
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial) (fun _ hb => hb)
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd hl hw =>
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_sameP_m160A hrd hwr (by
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
      exact hA.envWrite hr hw fun _ _ _ _ _ hrd hwr hok => hok.write_sameP_m160A hrd hwr (by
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

/-- **One runtime step of `Reorg-EndLifetimes` keeps m149A's per-root form on the peeled outer
    roots** (the threshold form at the current frame). -/
theorem DirectReorgEnd.anchOKP_m160A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γf Ξ : BC.LftCtx}
    {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env}
    (h : DirectReorgEnd D Δ Ξ Ω Ω') (hF : Env.OuterFramesFrozen Γf Ω) (hC : Ω.OuterCycleFree)
    (hlive : ∀ a ∈ Γf.frozen, BC.LftLive Ξ a) (hG : ∀ a ∈ G, BC.LftLive Ξ a)
    (hA : Env.AnchOKAllP_m160A G H Ω) : Env.AnchOKAllP_m160A G H Ω' := by
  have h' := h.anchOKFromP_m167B hF hC hlive hG hA.toFrom_m167B
  refine h'.toAll (le_antisymm ?_ h'.left)
  rw [h.curFrameLen_m45]

/-- **The runtime phase of `Reorg-EndLifetimes` keeps m149A's per-root form on the peeled outer
    roots** (twin of `ReorgEnd.anchOK_m149A`). -/
theorem ReorgEnd.anchOKP_m160A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γf Ξ : BC.LftCtx}
    {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env}
    (hsteps : ReorgEnd D Δ Ξ Ω Ω') (hF : Env.OuterFramesFrozen Γf Ω) (hC : Ω.OuterCycleFree)
    (hlive : ∀ a ∈ Γf.frozen, BC.LftLive Ξ a) (hG : ∀ a ∈ G, BC.LftLive Ξ a)
    (hA : Env.AnchOKAllP_m160A G H Ω) : Env.AnchOKAllP_m160A G H Ω' := by
  have key : Env.AnchOKAllP_m160A G H Ω' ∧ Env.OuterFramesFrozen Γf Ω' ∧ Ω'.OuterCycleFree := by
    induction hsteps with
    | refl => exact ⟨hA, hF, hC⟩
    | tail _ hstep ih =>
        obtain ⟨hA₁, hF₁, hC₁⟩ := ih
        obtain ⟨hF₂, hC₂⟩ := hstep.outerFramesFrozen_of_live hF₁ hC₁ hlive
        exact ⟨hstep.anchOKP_m160A hF₁ hC₁ hlive hG hA₁, hF₂, hC₂⟩
  exact key.left

/-! ### The lifetime-ending sub-phase -/

theorem Values.peelW_getElem_m160A (vs : List Value) (i : Nat)
    (h : i < (Values.peelW_m155I vs).length) (h' : i < vs.length) :
    (Values.peelW_m155I vs)[i] = (vs[i]).peelW_m155I := by
  have := Values.peelW_getElem?_m155I vs i
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h'] at this
  simpa using this

/-- **`Value.EndLifetimes` relates the peels**: it keeps every constructor, the wrappers
    included. -/
theorem Value.EndLifetimes.peelW_m160A {D : BC.DeclCtx} {Ξ : BC.LftCtx} {r r' : Value}
    (h : r.EndLifetimes D Ξ r') : r.peelW_m155I.EndLifetimes D Ξ r'.peelW_m155I := by
  induction h with
  | lit h1 h2 =>
      subst h1 h2
      exact .lit rfl rfl
  | var h1 h2 _ ih =>
      subst h1 h2
      exact .var rfl rfl ih
  | mutLoan h1 h2 ht hlen hall =>
      subst h1 h2
      exact .mutLoan rfl rfl ht hlen hall
  | cyclicMutLoan h1 h2 ht hlen hall =>
      subst h1 h2
      exact .cyclicMutLoan rfl rfl ht hlen hall
  | fakeMutLoan h1 h2 _ ih =>
      subst h1 h2
      exact .fakeMutLoan rfl rfl ih
  | shrLoan h1 h2 _ ih =>
      subst h1 h2
      simpa only [Value.peelW_m155I] using ih
  | shrBorrow h1 h2 h3 h4 =>
      subst h1 h2
      exact .shrBorrow rfl rfl h3 h4
  | deadShrBorrowNone h1 h2 h3 h4 =>
      subst h1 h2
      exact .deadShrBorrowNone rfl rfl h3 h4
  | deadShrBorrowSome h1 h2 h3 h4 _ ih =>
      subst h1 h2
      exact .deadShrBorrowSome rfl rfl h3 h4 ih
  | resBorrow h1 h2 h3 hlen hall h4 h5 =>
      subst h1 h2
      exact .resBorrow rfl rfl h3 hlen hall h4 h5
  | activatedResBorrow h1 h2 h3 h4 _ ih =>
      subst h1 h2
      exact .activatedResBorrow rfl rfl h3 h4 ih
  | cyclicResBorrow h1 h2 h3 hlen hall h4 h5 =>
      subst h1 h2
      exact .cyclicResBorrow rfl rfl h3 hlen hall h4 h5
  | resLoan h1 h2 h3 _ h4 hlen hall ih =>
      subst h1 h2
      exact .resLoan rfl rfl h3 ih h4 hlen hall
  | activatedResLoan h1 h2 h3 h4 h5 _ ih =>
      subst h1 h2
      exact .activatedResLoan rfl rfl h3 h4 h5 ih
  | cyclicResLoan h1 h2 h3 hlen hall _ ih =>
      subst h1 h2
      exact .cyclicResLoan rfl rfl h3 hlen hall ih
  | box h1 h2 _ ih =>
      subst h1 h2
      exact .box rfl rfl ih
  | botNone h1 h2 hc =>
      subst h1 h2
      exact .botNone rfl rfl hc
  | botSome h1 h2 _ hc ih =>
      subst h1 h2
      exact .botSome rfl rfl ih hc
  | @tuple v v' vs vs' h1 h2 hlen _ ih =>
      subst h1 h2
      refine .tuple rfl rfl (by simp only [Values.peelW_length_m160A, hlen]) fun i hi => ?_
      have hi' : i < vs.length := by simpa only [Values.peelW_length_m160A] using hi
      rw [Values.peelW_getElem_m160A vs i hi hi',
        Values.peelW_getElem_m160A vs' i (by simpa only [Values.peelW_length_m160A, ← hlen] using hi)
          (by rw [← hlen]; exact hi')]
      exact ih i hi'
  | mutBorrow h1 h2 h3 h4 _ ih =>
      subst h1 h2
      exact .mutBorrow rfl rfl h3 h4 ih
  | deadMutBorrowNone h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      exact .deadMutBorrowNone rfl rfl h3 h4 h5 h6
  | deadMutBorrowSome h1 h2 h3 h4 h5 h6 _ ih =>
      subst h1 h2
      exact .deadMutBorrowSome rfl rfl h3 h4 h5 h6 ih
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 _ ih =>
      subst h1 h2
      exact .cyclicMutBorrow rfl rfl h3 h4 h5 h6 ih
  | pinnedMutBorrow h1 h2 h3 h4 h5 _ ih =>
      subst h1 h2
      exact .pinnedMutBorrow rfl rfl h3 h4 h5 ih
  | virtualMutLoan h1 h2 _ h3 hlen hall ih =>
      subst h1 h2
      exact .virtualMutLoan rfl rfl ih h3 hlen hall
  | @adt v v' T n αs αs' θ₀ θ'₀ τs ρs υs υs' ηs ζ ζ' φ h1 h2 hlenα hα hlenτ hτ hθ hlenυ _ hζ ih =>
      subst h1 h2
      refine .adt rfl rfl hlenα hα hlenτ hτ hθ
        (by simp only [Values.peelW_length_m160A, hlenυ]) (fun k hk => ?_) hζ
      have hk' : k < υs.length := by simpa only [Values.peelW_length_m160A] using hk
      rw [Values.peelW_getElem_m160A υs k hk hk',
        Values.peelW_getElem_m160A υs' k
          (by simpa only [Values.peelW_length_m160A, ← hlenυ] using hk)
          (by rw [← hlenυ]; exact hk')]
      exact ih k hk'
  | @cons v v' T n τs ρs υs υs' h1 h2 hlenτ hτ hlenυ _ ih =>
      subst h1 h2
      refine .cons rfl rfl hlenτ hτ (by simp only [Values.peelW_length_m160A, hlenυ])
        (fun k hk => ?_)
      have hk' : k < υs.length := by simpa only [Values.peelW_length_m160A] using hk
      rw [Values.peelW_getElem_m160A υs k hk hk',
        Values.peelW_getElem_m160A υs' k
          (by simpa only [Values.peelW_length_m160A, ← hlenυ] using hk)
          (by rw [← hlenυ]; exact hk')]
      exact ih k hk'
  | @variants v v' T n τs ρs υs υs' V V' h1 h2 hlenυ _ hV ih =>
      subst h1 h2
      refine .variants rfl rfl (by simp only [Values.peelW_length_m160A, hlenυ])
        (fun k hk => ?_) hV
      have hk' : k < υs.length := by simpa only [Values.peelW_length_m160A] using hk
      rw [Values.peelW_getElem_m160A υs k hk hk',
        Values.peelW_getElem_m160A υs' k
          (by simpa only [Values.peelW_length_m160A, ← hlenυ] using hk)
          (by rw [← hlenυ]; exact hk')]
      exact ih k hk'
  | fnPtr h1 h2 hlen hall h3 h4 =>
      subst h1 h2
      exact .fnPtr rfl rfl hlen hall h3 h4
  | ifThenElse h1 h2 _ h3 h4 ih =>
      subst h1 h2
      simpa only [Value.peelW_m155I] using ih

/-- **`Env.EndLifetimes` keeps the peeled form** (twin of `Env.AnchOKAll_m149A.endLifetimes`). -/
theorem Env.AnchOKAllP_m160A.endLifetimes {D : BC.DeclCtx} {Γ : BC.LftCtx} {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {Ω Ω' : Env} (h : Env.AnchOKAllP_m160A G H Ω)
    (hend : Env.EndLifetimes D Γ Ω Ω') : Env.AnchOKAllP_m160A G H Ω' := by
  intro i x root' hi hget'
  have hi' : Ω.curFrame.bindings.length ≤ i := by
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

end BorrowCheck.LLBCA

end
