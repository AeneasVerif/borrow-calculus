module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchStored
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned2

@[expose] public section

/-!
# `outer_anchor`: configuration paths (round m151D)

A *configuration* of `outer_anchor` in a root is a path `Q ++ .loan :: .loan :: R`: `Q` visible,
an activated reserved loan at `Q`, its fake loan, and a structural path `R` of the given-back
value. In a root whose constructor applications carry no hidden lifetime
(`Value.UnfoldedClean`, given by local well-formedness), a configuration path is pinnable for
every set of lifetimes (`Value.anchPinnable_m151D`): the pin premise of m147's OAV is idle there,
which is why the stored form `Value.AnchStored_m151D` drops it. A cyclic mutable loan is never the
direct child of a visible activated reserved loan at a state with `closed_cycles`
(`Env.ClosedCycles.not_anchChild_cyclic_m151D`).
-/

namespace BorrowCheck.LLBCA

/-- A structural path is a visible path (copy of `Value.StructAlong.visibleAlong_m146D`, which
    sits downstream). -/
theorem Value.StructAlong.visibleAlong_m151D : ∀ {v : Value} {P : PathElems},
    v.StructAlong P → v.VisibleAlong P
  | _, [], _ => Value.visibleAlong_nil _
  | v, e :: P, h => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs⟩ := h
              exact Value.visibleAlong_cons.mpr ⟨c, by simpa [Value.visibleChildAt] using hc,
                Value.StructAlong.visibleAlong_m151D hs⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | box c =>
          cases e with
          | deref =>
              exact Value.visibleAlong_cons.mpr ⟨c, rfl, Value.StructAlong.visibleAlong_m151D h⟩
          | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | mutBorrow _ _ _ _ _ c =>
          cases e with
          | deref =>
              exact Value.visibleAlong_cons.mpr ⟨c, rfl, Value.StructAlong.visibleAlong_m151D h⟩
          | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | adt _ _ b _ _ vs _ _ _ =>
          cases b with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field _ | ifThenElse =>
                  exact (show False from h).elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hs⟩ := h
                  exact Value.visibleAlong_cons.mpr ⟨c, by simpa [Value.visibleChildAt] using hc,
                    Value.StructAlong.visibleAlong_m151D hs⟩
              | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | _ =>
          cases e with
          | var | deref | loan | cycle | bot | field _ | ifThenElse =>
              exact (show False from h).elim

/-- (copy of `Value.StructAlong.edges_m146D`, which sits downstream) -/
theorem Value.StructAlong.edges_m151D : ∀ {v : Value} {P : PathElems}, v.StructAlong P →
    ∀ e ∈ P, e = .deref ∨ ∃ i, e = .field i
  | _, [], _ => fun _ he => absurd he (List.not_mem_nil)
  | v, e :: P, h => by
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | hm
      · cases v with
        | tuple vs =>
            cases e' with
            | field i => exact .inr ⟨i, rfl⟩
            | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | box c =>
            cases e' with
            | deref => exact .inl rfl
            | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | mutBorrow _ _ _ _ _ c =>
            cases e' with
            | deref => exact .inl rfl
            | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | adt _ _ b _ _ vs _ _ _ =>
            cases b with
            | false =>
                cases e' with
                | var | deref | loan | cycle | bot | field _ | ifThenElse =>
                    exact (show False from h).elim
            | true =>
                cases e' with
                | field i => exact .inr ⟨i, rfl⟩
                | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | _ =>
            cases e' with
            | var | deref | loan | cycle | bot | field _ | ifThenElse =>
                exact (show False from h).elim
      · cases v with
        | tuple vs =>
            cases e with
            | field i =>
                obtain ⟨c, -, hc⟩ := h
                exact Value.StructAlong.edges_m151D hc e' hm
            | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | box c =>
            cases e with
            | deref => exact Value.StructAlong.edges_m151D (v := c) h e' hm
            | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | mutBorrow _ _ _ _ _ c =>
            cases e with
            | deref => exact Value.StructAlong.edges_m151D (v := c) h e' hm
            | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | adt _ _ b _ _ vs _ _ _ =>
            cases b with
            | false =>
                cases e with
                | var | deref | loan | cycle | bot | field _ | ifThenElse =>
                    exact (show False from h).elim
            | true =>
                cases e with
                | field i =>
                    obtain ⟨c, -, hc⟩ := h
                    exact Value.StructAlong.edges_m151D hc e' hm
                | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
        | _ =>
            cases e with
            | var | deref | loan | cycle | bot | field _ | ifThenElse =>
                exact (show False from h).elim

/-- A set of variants (proof-only, round m637A). -/
def Value.IsVariantsNode : Value → Prop
  | .variants .. => True
  | _ => False

/-- No set of variants strictly above the end of `P` (proof-only, round m637A). The fields of a
    set of variants are visible, but BC's structural walk (`BC.Ty.StructAt`) does not enter a set
    of variants, so a visible structural path is a structural path only when it crosses none. -/
def Value.NoVariantsAlong (v : Value) (P : PathElems) : Prop :=
  ∀ Q e S c, P = Q ++ e :: S → Read v Q c → ¬ c.IsVariantsNode

theorem Value.NoVariantsAlong.root {v : Value} {e : PathElem} {P : PathElems}
    (h : v.NoVariantsAlong (e :: P)) : ¬ v.IsVariantsNode :=
  h [] e P v rfl (.base rfl rfl)

theorem Value.NoVariantsAlong.child {v c : Value} {e : PathElem} {P : PathElems}
    (h : v.NoVariantsAlong (e :: P)) (hc : v.childAt e = some c) : c.NoVariantsAlong P :=
  fun Q e' S d hP hr => h (e :: Q) e' S d (by rw [hP]; rfl) (Read.cons_iff.mpr ⟨c, hc, hr⟩)

/-- One step of a structural path: a visible `deref`/`field` child of a node that is not a set of
    variants. -/
theorem Value.StructAlong.cons_of_visible_m637 {v c : Value} {e : PathElem} {P : PathElems}
    (hc : v.visibleChildAt e = some c) (he : e = .deref ∨ ∃ i, e = .field i)
    (hv : ¬ v.IsVariantsNode) (h : c.StructAlong P) : v.StructAlong (e :: P) := by
  rcases he with rfl | ⟨i, rfl⟩
  · cases v with
    | mutBorrow _ _ _ _ _ w =>
        simp only [Value.visibleChildAt, Option.some.injEq] at hc
        subst hc
        exact h
    | box w =>
        simp only [Value.visibleChildAt, Option.some.injEq] at hc
        subst hc
        exact h
    | _ => simp [Value.visibleChildAt] at hc
  · cases v with
    | tuple vs =>
        simp only [Value.visibleChildAt] at hc
        exact ⟨c, hc, h⟩
    | adt _ _ b _ _ vs _ _ _ =>
        cases b with
        | true =>
            simp only [Value.visibleChildAt] at hc
            exact ⟨c, hc, h⟩
        | false => simp [Value.visibleChildAt] at hc
    | variants => exact absurd trivial hv
    | _ => simp [Value.visibleChildAt] at hc

/-- The head of a structural path. -/
theorem Value.StructAlong.head_m637 {v : Value} {e : PathElem} {P : PathElems}
    (h : v.StructAlong (e :: P)) :
    ∃ c, v.visibleChildAt e = some c ∧ c.StructAlong P ∧ (e = .deref ∨ ∃ i, e = .field i) ∧
      ¬ v.IsVariantsNode := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨c, hc, hs⟩ := h
          exact ⟨c, hc, hs, .inr ⟨i, rfl⟩, fun h => h⟩
      | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
  | box c =>
      cases e with
      | deref => exact ⟨c, rfl, h, .inl rfl, fun h => h⟩
      | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
  | mutBorrow _ _ _ _ _ c =>
      cases e with
      | deref => exact ⟨c, rfl, h, .inl rfl, fun h => h⟩
      | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
  | adt _ _ b _ _ vs _ _ _ =>
      cases b with
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | field _ | ifThenElse =>
              exact (show False from h).elim
      | true =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs⟩ := h
              exact ⟨c, hc, hs, .inr ⟨i, rfl⟩, fun h => h⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot
    | fnPtr | ifThenElse | variants =>
      cases e with
      | var | deref | loan | cycle | bot | field _ | ifThenElse => exact (show False from h).elim

/-- A structural path crosses no set of variants. -/
theorem Value.StructAlong.noVariantsAlong_m637 : ∀ {v : Value} {P : PathElems},
    v.StructAlong P → v.NoVariantsAlong P
  | _, [], _ => fun Q e S _ hP => absurd hP (by simp)
  | v, e :: P, h => by
      obtain ⟨c, hc, hcs, -, hnv⟩ := h.head_m637
      have hn := Value.StructAlong.noVariantsAlong_m637 hcs
      intro Q e' S d hP hr
      cases Q with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          exact hnv
      | cons e₀ Q =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
          rw [Value.childAt_of_visibleChildAt hc] at hc'
          cases hc'
          exact hn Q e' S d hP hr'

/-- A visible structural path crossing no set of variants is a structural path. -/
theorem Value.StructAlong.of_visibleAlong_m151D : ∀ {v : Value} {P : PathElems},
    v.VisibleAlong P → (∀ e ∈ P, e = .deref ∨ ∃ i, e = .field i) → v.NoVariantsAlong P →
      v.StructAlong P
  | _, [], _, _, _ => trivial
  | v, e :: P, hv, he, hn => by
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      exact Value.StructAlong.cons_of_visible_m637 hc (he e List.mem_cons_self) hn.root
        (Value.StructAlong.of_visibleAlong_m151D hcv
          (fun e' h' => he e' (List.mem_cons_of_mem e h'))
          (hn.child (Value.childAt_of_visibleChildAt hc)))

/-- **Transport of structural paths** along a relation that maps visible children to related
    visible children and reflects sets of variants. -/
theorem Value.StructAlong.of_sim_m637 (R : Value → Value → Prop)
    (hvis : ∀ x y e c, R x y → x.visibleChildAt e = some c →
      ∃ d, y.visibleChildAt e = some d ∧ R c d)
    (hk : ∀ x y, R x y → y.IsVariantsNode → x.IsVariantsNode) :
    ∀ {P : PathElems} {x y : Value}, R x y → x.StructAlong P → y.StructAlong P
  | [], _, _, _, _ => trivial
  | _ :: _, x, y, hR, h => by
      obtain ⟨c, hc, hcs, he, hnv⟩ := h.head_m637
      obtain ⟨d, hd, hR'⟩ := hvis x y _ c hR hc
      exact Value.StructAlong.cons_of_visible_m637 hd he (fun hy => hnv (hk x y hR hy))
        (Value.StructAlong.of_sim_m637 R hvis hk hR' hcs)

/-- A structural path splits at a read. -/
theorem Value.StructAlong.split_m637 {y : Value} {P : PathElems} :
    ∀ {v : Value} {U : PathElems}, Read v U y → v.StructAlong (U ++ P) →
      v.StructAlong U ∧ y.StructAlong P
  | v, [], hr, hs => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨trivial, hs⟩
  | v, e :: U, hr, hs => by
      obtain ⟨c, hc, hcs, he, hnv⟩ := Value.StructAlong.head_m637 hs
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_of_visibleChildAt hc] at hc'
      cases hc'
      obtain ⟨hU, hP⟩ := Value.StructAlong.split_m637 hr' hcs
      exact ⟨Value.StructAlong.cons_of_visible_m637 hc he hnv hU, hP⟩

/-- A write at a nonempty path keeps whether the root is a set of variants. -/
theorem Write.isVariantsNode_cons_m637 {old nv r : Value} {e : PathElem} {S : PathElems}
    (h : Write old (e :: S) nv r) : r.IsVariantsNode ↔ old.IsVariantsNode := by
  cases h with
  | base hP _ => cases hP
  | _ => simp_all [Value.IsVariantsNode]

/-- **A write keeps the structural paths that do not strictly extend the written position.** -/
theorem Write.structAlong_iff_m637 {v nv out : Value} {W : PathElems} (h : Write v W nv out)
    (P : PathElems) (hP : ∀ e S, P ≠ W ++ e :: S) : out.StructAlong P ↔ v.StructAlong P := by
  have hext : ∀ Q e S S', P = Q ++ e :: S → Q ≠ W ++ S' := by
    intro Q e S S' hPQ hQ
    subst hQ
    cases S' with
    | nil => exact hP e S (by simp [hPQ])
    | cons x S' => exact hP x (S' ++ e :: S) (by simp [hPQ])
  have hnv : out.NoVariantsAlong P ↔ v.NoVariantsAlong P := by
    constructor
    · intro hn Q e S c hPQ hr hc
      by_cases hWQ : W <+: Q
      · obtain ⟨S', rfl⟩ := hWQ
        exact hext _ e S S' hPQ rfl
      · by_cases hQW : Q <+: W
        · obtain ⟨S'', rfl⟩ := hQW
          cases S'' with
          | nil => exact hWQ ⟨[], by simp⟩
          | cons x S'' =>
              obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := h.split
              obtain rfl := Read.det hr₁ hr
              exact hn Q e S v₁' hPQ hw₀.readback ((hw₁.isVariantsNode_cons_m637).mpr hc)
        · exact hn Q e S c hPQ ((h.read_disjoint_value ⟨hWQ, hQW⟩).mpr hr) hc
    · intro hn Q e S c hPQ hr hc
      rcases h.read_cases hr with ⟨-, hr'⟩ | ⟨S', rfl, -⟩ | ⟨S'', rfl, hne, old, hro, hwo⟩
      · exact hn Q e S c hPQ hr' hc
      · exact hext _ e S S' hPQ rfl
      · cases S'' with
        | nil => exact hne rfl
        | cons x S'' => exact hn Q e S old hPQ hro ((hwo.isVariantsNode_cons_m637).mp hc)
  constructor
  · intro ho
    exact Value.StructAlong.of_visibleAlong_m151D
      ((h.visibleAlong_iff P hP).mp ho.visibleAlong_m151D) ho.edges_m151D
      (hnv.mp ho.noVariantsAlong_m637)
  · intro hv
    exact Value.StructAlong.of_visibleAlong_m151D
      ((h.visibleAlong_iff P hP).mpr hv.visibleAlong_m151D) hv.edges_m151D
      (hnv.mpr hv.noVariantsAlong_m637)

/-- **A configuration path is pinnable** for every set of lifetimes, in a root whose constructor
    applications carry no hidden lifetime. -/
theorem Value.anchPinnable_m151D {H : Lifetime → Prop} {root v : Value} {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} (hcl : root.UnfoldedClean) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) : root.PinnableAlong H (Q ++ .loan :: .loan :: R) := by
  have hclA := UnfoldedClean.read hcl hrK
  have hfml : (Value.fakeMutLoan γ v).VisibleAlong (.loan :: R) :=
    Value.visibleAlong_cons.mpr ⟨v, rfl, hR.visibleAlong_m151D⟩
  have hclF : (Value.fakeMutLoan γ v).UnfoldedClean :=
    UnfoldedClean.child hclA (e := .loan) rfl
  have h2 : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).PinnableAlong H
      (.loan :: .loan :: R) := by
    intro P₁ e P₂ u hP hu
    cases P₁ with
    | nil =>
        rw [Read.det hu (.base rfl rfl)]
        simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
    | cons e₁ P₁' =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, hP⟩ := hP
        obtain ⟨d, hd, hdu⟩ := Read.cons_iff.mp hu
        simp only [Value.childAt, Option.some.injEq] at hd
        subst hd
        exact hfml.pinnableAlong hclF P₁' e P₂ u hP hdu
  exact (hvis.pinnableAlong hcl).append hrK h2

/-- A visible path read below its prefix stays visible (copy of
    `Value.visibleAlong_append_read`, which sits downstream). -/
theorem Value.visibleAlong_append_read_m151D {v w : Value} {A B : PathElems}
    (h : v.VisibleAlong (A ++ B)) (hr : Read v A w) : w.VisibleAlong B := by
  induction A generalizing v with
  | nil =>
      have hwv : w = v := Read.det hr (.base rfl rfl)
      subst hwv
      simpa using h
  | cons e A ih =>
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp h
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      have hcc : c' = c := Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      subst hcc
      exact ih hcv hr'

/-- **The per-root form from the pinned form**: in a root whose constructor applications carry
    no hidden lifetime, OAV with the pin premise (for any pin predicate) gives OAV without it. -/
theorem Value.anchStored_of_pinned_m151D {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop}
    {root : Value} (hcl : root.UnfoldedClean)
    (hchild : ∀ (Q : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (c : Value), root.VisibleAlong Q →
      Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c) → c.AnchChildOk_m148I (· ∈ G))
    (hmb : ∀ (Q : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems) (ℓ : LoanId)
      (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      root.VisibleAlong Q → Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
      v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      root.PinnableAlong (H α₀) (Q ++ .loan :: .loan :: R) → α₀ ∈ G) :
    root.AnchStored_m151D G :=
  ⟨hchild, fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hrK hR hrM =>
    hmb Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hrK hR hrM
      (Value.anchPinnable_m151D hcl hvis hrK hR)⟩

/-- **No cyclic mutable loan is the direct child of a visible activated reserved loan** at a
    state with `closed_cycles`: its cyclic borrow's `.cycle` would lie on the visible path. -/
theorem Env.ClosedCycles.not_anchChild_cyclic_m151D {Ω : Env} (hcc : Ω.ClosedCycles)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f' : BC.Ty} {τs : List BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.cyclicMutLoan vis ℓ Α_c α τ_f' τs))) :
    False := by
  have hlook : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrL : EnvRead Ω ⟨i, Q ++ [PathElem.loan]⟩ (.cyclicMutLoan vis ℓ Α_c α τ_f' τs) :=
    .base hlook (hrK.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩))
  obtain ⟨π_b, β', τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := hcc.1 hrL
  obtain ⟨hpos, S, hS⟩ := hpre
  obtain ⟨posb, Pb⟩ := π_b
  simp only at hpos hS
  subst hpos
  /- `Pb ++ [cycle] ++ S = Q ++ [loan]`: the `.cycle` lies inside `Q`. -/
  have hS' : Pb ++ PathElem.cycle :: S = Q ++ [PathElem.loan] := by simpa using hS
  cases S using List.reverseRecOn with
  | nil =>
      have h := congrArg List.getLast? hS'
      simp at h
  | append_singleton S e _ =>
      have hS'' : (Pb ++ PathElem.cycle :: S) ++ [e] = Q ++ [PathElem.loan] := by simpa using hS'
      obtain ⟨hQ, -⟩ := List.append_inj' hS'' rfl
      subst hQ
      cases hb with
      | base hl hrb =>
          obtain rfl : _ = root := Option.some.inj
            ((show Ω.lookup posb = _ from hl).symm.trans (show Ω.lookup posb = some root from hlook))
          have hv := Value.visibleAlong_append_read_m151D hvis hrb
          obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hv
          simp [Value.visibleChildAt] at hc

end BorrowCheck.LLBCA

end
