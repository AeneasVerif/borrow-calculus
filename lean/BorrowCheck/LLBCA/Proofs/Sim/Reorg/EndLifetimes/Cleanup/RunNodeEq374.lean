module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RunArrival

/-!
# The identifier companion of the End run and the C3 walk-start coordinates (round m374A)

Proof-only (`reports/bc3-wA-m374.md`, round C3 of `reports/bc3-wI-m370.md`, with the producer core
corrected by `reports/bc3-wC-m373.md` cp. 4). The walk-start producer of the landing invariant
(`Call.Env.pendingLandedInv_assemble_m49w3`) must give the landing slots in C3's coordinates
(`Value.DropFaithful_m374A`, faithful to the closing drop). Its two ingredients:
* **the identifier companion of the run** (`Env.RunNodeEq_m374A`): every readable outer node of a
  run state is at or below an arrival point, or has the hidden-shared-loan identifier of `Ω₀`'s
  node at its run-coordinate preimage (`Value.SwapCoord_m49w3`); carried by every rule of
  `DirectReorgEnd` (`DirectReorgEnd.nodeEq_m374A`, the case split of m49's
  `DirectReorgEnd.nodeCorr_m49w3`: in-place rewrites keep the identifier — ReorgEnd-SharedLoan
  keeps the visibility and the identifier —, leaves are no hidden loans, landings are at or below
  an arrival point, a borrow made cyclic moves its content to the `cycle` edge), by the shared-borrow
  batch and by the metadata End;
* **the producer core** (`Value.dropLiftDF_m374A`, m373C's `Value.dropLiftDF'`): along the run
  coordinates `Q` of an arrival point, the companion along the STRICT prefixes of `Q` only (the
  landed content and the node at `Q` are new) and the uniqueness of the hidden loans of the
  pre-drop value (`Env.WellFormed.loanUnique`) make the closing drop's image of `Q` a C3 image of
  the arrival point.
No step between the End's entry and the walk creates a hidden shared loan above an untouched place
or un-hides one (`reports/bc3-wC-m373.md` A6): the companion records exactly that.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The producer core (m370I / m373C, ported) -/

/-- The run coordinates are deterministic in the `Ω₀` path. -/
theorem Value.SwapCoord_m49w3.det_m374A {v₀ : Value} {X₀ Y : PathElems}
    (h : Value.SwapCoord_m49w3 v₀ X₀ Y) :
    ∀ {X₀'}, Value.SwapCoord_m49w3 v₀ X₀' Y → X₀' = X₀ := by
  induction h with
  | nil => intro X₀' h'; cases h'; rfl
  | @keep v c e P₀ P hc _ ih =>
      intro X₀' h'
      cases h' with
      | keep hc' h'' =>
          rw [hc] at hc'
          cases hc'
          rw [ih h'']
      | cycleSwap hd _ =>
          rw [Value.childAt_deref_of_cycle_m374A hc] at hd
          cases hd
  | @cycleSwap v c P₀ P hc _ ih =>
      intro X₀' h'
      cases h' with
      | keep hc' _ =>
          rw [Value.childAt_deref_of_cycle_m374A hc'] at hc
          cases hc
      | cycleSwap hd h'' =>
          rw [hc] at hd
          cases hd
          rw [ih h'']

/-- Proof-only (round m374A): **the identifier companion along `Q`**: every node of `v` at a
    STRICT prefix of `Q` has the hidden-shared-loan identifier of the node of `v₀` at the
    corresponding place (m373C's correction: the strict prefixes only). -/
def Value.HidEqAlong_m374A (v₀ v : Value) (Q : PathElems) : Prop :=
  ∀ (X₀ Y : PathElems) (n₀ n : Value), Value.SwapCoord_m49w3 v₀ X₀ Y → Y <+: Q → Y ≠ Q →
    Read v₀ X₀ n₀ → Read v Y n → Value.hidShrId_m374A n₀ = Value.hidShrId_m374A n

theorem Value.HidEqAlong_m374A.child {v₀ v c₀ c : Value} {e : PathElem} {Q : PathElems}
    (h : Value.HidEqAlong_m374A v₀ v (e :: Q)) (hc₀ : v₀.childAt e = some c₀)
    (hc : v.childAt e = some c) : Value.HidEqAlong_m374A c₀ c Q := by
  intro X₀ Y n₀ n hs hY hne hr₀ hr
  exact h (e :: X₀) (e :: Y) n₀ n (.keep hc₀ hs) (List.cons_prefix_cons.mpr ⟨rfl, hY⟩)
    (fun he => hne (List.cons.inj he).2) (Read.cons_iff.mpr ⟨_, hc₀, hr₀⟩)
    (Read.cons_iff.mpr ⟨_, hc, hr⟩)

theorem Value.HidEqAlong_m374A.childSwap {v₀ v c₀ c : Value} {Q : PathElems}
    (h : Value.HidEqAlong_m374A v₀ v (.cycle :: Q)) (hc₀ : v₀.childAt .deref = some c₀)
    (hc : v.childAt .cycle = some c) : Value.HidEqAlong_m374A c₀ c Q := by
  intro X₀ Y n₀ n hs hY hne hr₀ hr
  exact h (.deref :: X₀) (.cycle :: Y) n₀ n (.cycleSwap hc₀ hs)
    (List.cons_prefix_cons.mpr ⟨rfl, hY⟩) (fun he => hne (List.cons.inj he).2)
    (Read.cons_iff.mpr ⟨_, hc₀, hr₀⟩) (Read.cons_iff.mpr ⟨_, hc, hr⟩)

theorem Value.HidEqAlong_m374A.root {v₀ v : Value} {e : PathElem} {Q : PathElems}
    (h : Value.HidEqAlong_m374A v₀ v (e :: Q)) :
    Value.hidShrId_m374A v₀ = Value.hidShrId_m374A v :=
  h [] [] v₀ v .nil List.nil_prefix (by simp) (.base rfl rfl) (.base rfl rfl)

/-- Proof-only (round m374A): **the hidden shared loans of `v` have pairwise distinct
    identifiers** (`Env.WellFormed.loanUnique`'s value form). -/
def Value.HidUnique_m374A (v : Value) : Prop :=
  ∀ (Y Y' : PathElems) (n n' : Value) (ℓ : LoanId), Read v Y n → Read v Y' n' →
    Value.hidShrId_m374A n = some ℓ → Value.hidShrId_m374A n' = some ℓ → Y' = Y

theorem Value.HidUnique_m374A.child {v c : Value} {e : PathElem} (h : Value.HidUnique_m374A v)
    (hc : v.childAt e = some c) : Value.HidUnique_m374A c := by
  intro Y Y' n n' ℓ hr hr' hn hn'
  have := h (e :: Y) (e :: Y') n n' ℓ (Read.cons_iff.mpr ⟨_, hc, hr⟩)
    (Read.cons_iff.mpr ⟨_, hc, hr'⟩) hn hn'
  simpa using this

/-- A hidden shared loan is a loan of the same identifier. -/
theorem Value.loanId_of_hidShrId_m374A {n : Value} {ℓ : LoanId}
    (h : Value.hidShrId_m374A n = some ℓ) : n.loanId = some ℓ := by
  cases n with
  | shrLoan vis ℓ' α w =>
      cases vis with
      | true => simp [Value.hidShrId_m374A] at h
      | false =>
          simp only [Value.hidShrId_m374A, Option.some.injEq] at h
          subst h
          rfl
  | _ => simp [Value.hidShrId_m374A] at h

/-- **Uniqueness of the hidden loans of a binding**, from the environment's loan uniqueness. -/
theorem Value.HidUnique_m374A.of_loanUnique {Ω : Env} {j : Nat} {b : BC.Binder} {r : Value}
    (hU : ∀ {q q' : Path} {n n' : Value} {ℓ : LoanId}, EnvRead Ω q n → EnvRead Ω q' n' →
      n.loanId = some ℓ → n'.loanId = some ℓ → q' = q)
    (hb : Ω.bindings[j]? = some (b, r)) : Value.HidUnique_m374A r := by
  intro Y Y' n n' ℓ hr hr' hn hn'
  have := hU (q := ⟨j, Y⟩) (q' := ⟨j, Y'⟩) (EnvRead.of_binding_m47w3 hb hr)
    (EnvRead.of_binding_m47w3 hb hr') (Value.loanId_of_hidShrId_m374A hn)
    (Value.loanId_of_hidShrId_m374A hn')
  exact congrArg Path.projs this

/-- The drop keeps the identifier of a node it does not erase. -/
theorem Value.hidShrId_dropDeadHidden_m374A {x : Value}
    (hx : ∀ ℓ w, x ≠ .shrLoan false ℓ none w) :
    Value.hidShrId_m374A x.dropDeadHidden = Value.hidShrId_m374A x := by
  cases x with
  | shrLoan vis ℓ α w =>
      cases vis with
      | true => simp [Value.dropDeadHidden, Value.hidShrId_m374A]
      | false =>
          cases α with
          | none => exact absurd rfl (hx ℓ w)
          | some a => simp [Value.dropDeadHidden, Value.hidShrId_m374A]
  | deadMutBorrow _ _ _ _ _ v? =>
      cases v? with
      | none => simp [Value.dropDeadHidden, Value.hidShrId_m374A]
      | some _ => simp [Value.dropDeadHidden, Value.hidShrId_m374A]
  | deadShrBorrow _ _ _ v? =>
      cases v? with
      | none => simp [Value.dropDeadHidden, Value.hidShrId_m374A]
      | some _ => simp [Value.dropDeadHidden, Value.hidShrId_m374A]
  | bot v? _ =>
      cases v? with
      | none => simp [Value.dropDeadHidden, Value.hidShrId_m374A]
      | some _ => simp [Value.dropDeadHidden, Value.hidShrId_m374A]
  | lit | fnPtr | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | var | tuple | variants | mutLoan | mutBorrow | pinnedMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | box | adt | ifThenElse =>
      simp [Value.dropDeadHidden, Value.hidShrId_m374A]

/-- **An erased hidden loan's identifier is not at the root of the dropped content** (uniqueness:
    the root of `w`'s drop is the drop of a node of `w` the drop does not erase). -/
theorem Value.erase_ne_m374A {ℓ : LoanId} {w : Value}
    (hu : Value.HidUnique_m374A (.shrLoan false ℓ none w)) :
    Value.hidShrId_m374A w.dropDeadHidden ≠ some ℓ := by
  intro h
  obtain ⟨P, x, hr, hx, hd, -⟩ := Value.dropDeadHidden_peel w
  rw [← hd, Value.hidShrId_dropDeadHidden_m374A hx] at h
  have := hu [] (.loan :: P) (.shrLoan false ℓ none w) x ℓ (.base rfl rfl)
    (Read.cons_iff.mpr ⟨_, rfl, hr⟩) rfl h
  simp at this

/-- No drop below: the run's coordinates are C3 coordinates of the same value (m373C's
    `Value.SwapCoord.toDF'`: the companion along the strict prefixes of `Q`). -/
theorem Value.SwapCoord_m49w3.toDF_m374A {v₀ : Value} {P₀ Q : PathElems}
    (hs : Value.SwapCoord_m49w3 v₀ P₀ Q) :
    ∀ {v : Value} {S : PathElems} {n : Value}, Read v (Q ++ S) n →
      Value.HidEqAlong_m374A v₀ v Q → Value.DropFaithful_m374A v₀ v P₀ Q := by
  induction hs with
  | nil => intro _ _ _ _ _; exact .nil
  | @keep v₀ c₀ e P₀ Q hc₀ _ ih =>
      intro v S n hr heq
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      have hroot := heq.root
      exact .keep hc₀ hc (fun ℓ hℓ => hroot ▸ hℓ) (ih hcr (heq.child hc₀ hc))
  | @cycleSwap v₀ c₀ P₀ Q hc₀ _ ih =>
      intro v S n hr heq
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      exact .cycleSwap hc₀ hc (ih hcr (heq.childSwap hc₀ hc))

/-- **The producer core** (m373C's `Value.dropLiftDF'`, the C3 version of
    `Call.Value.SwapCoord_m49w3.dropLift_m49w3`): along the run coordinates `Q` of an arrival point
    `P₀` of `v₀`, through the closing drop (`DropCorr`), the dropped image of `Q` has a prefix that
    is a C3 image of `P₀` in the DROPPED value — given the identifier companion along the strict
    prefixes of `Q` and the uniqueness of the hidden loans of the pre-drop value. -/
theorem Value.dropLiftDF_m374A {v₀ : Value} {P₀ Q : PathElems}
    (hs : Value.SwapCoord_m49w3 v₀ P₀ Q) :
    ∀ {v vd : Value} {S Qd : PathElems} {n : Value}, DropCorr v vd (Q ++ S) Qd →
      Read v (Q ++ S) n → Value.HidEqAlong_m374A v₀ v Q → Value.HidUnique_m374A v →
      ∃ Qd₁, Qd₁ <+: Qd ∧ Value.DropFaithful_m374A v₀ vd P₀ Qd₁ := by
  induction hs with
  | nil => intro _ _ _ _ _ _ _ _ _; exact ⟨[], List.nil_prefix, .nil⟩
  | @keep v₀ c₀ e P₀ Q hc₀ hs ih =>
      intro v vd S Qd n hd hr heq hu
      have hd' : DropCorr v vd (e :: (Q ++ S)) Qd := hd
      cases hd' with
      | same =>
          exact ⟨e :: Q, List.prefix_append _ _, Value.SwapCoord_m49w3.toDF_m374A
            (Value.SwapCoord_m49w3.keep hc₀ hs) (S := S) hr heq⟩
      | @erase ℓ w _ _ hdw =>
          have hroot := heq.root
          cases v₀ with
          | shrLoan vis ℓ' α₀ w₀ =>
              cases vis with
              | true => simp [Value.hidShrId_m374A] at hroot
              | false =>
                  simp only [Value.hidShrId_m374A, Option.some.injEq] at hroot
                  subst hroot
                  simp only [Value.childAt, Option.some.injEq] at hc₀
                  subst hc₀
                  obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  obtain ⟨Qd₁, hpre, hdf⟩ :=
                    ih hdw hcr (heq.child rfl rfl) (hu.child (e := .loan) rfl)
                  exact ⟨Qd₁, hpre, .erase (Value.erase_ne_m374A hu) hdf⟩
          | _ => simp [Value.hidShrId_m374A] at hroot
      | @step _ c d _ _ Qd' hv hcv hdv hdc =>
          obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hr
          rw [hcv] at hc'
          cases hc'
          obtain ⟨Qd₁, hpre, hdf⟩ := ih hdc hcr (heq.child hc₀ hcv) (hu.child hcv)
          refine ⟨e :: Qd₁, List.cons_prefix_cons.mpr ⟨rfl, hpre⟩, .keep hc₀ hdv ?_ hdf⟩
          intro ℓ hℓ
          rw [Value.hidShrId_dropDeadHidden_m374A hv, ← heq.root]
          exact hℓ
  | @cycleSwap v₀ c₀ P₀ Q hc₀ hs ih =>
      intro v vd S Qd n hd hr heq hu
      have hd' : DropCorr v vd (.cycle :: (Q ++ S)) Qd := hd
      cases hd' with
      | same =>
          exact ⟨.cycle :: Q, List.prefix_append _ _,
            Value.SwapCoord_m49w3.toDF_m374A (Value.SwapCoord_m49w3.cycleSwap hc₀ hs) (S := S)
              hr heq⟩
      | @step _ c d _ _ Qd' hv hcv hdv hdc =>
          obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hr
          rw [hcv] at hc'
          cases hc'
          obtain ⟨Qd₁, hpre, hdf⟩ := ih hdc hcr (heq.childSwap hc₀ hcv) (hu.child hcv)
          exact ⟨.cycle :: Qd₁, List.cons_prefix_cons.mpr ⟨rfl, hpre⟩, .cycleSwap hc₀ hdv hdf⟩

/-- Back along a drop correspondence, a readable target path has a readable source path. -/
theorem DropCorr.read_back_m374A {v t : Value} {Q' Q : PathElems} (h : DropCorr v t Q' Q) :
    ∀ {n : Value}, Read t Q n → ∃ n', Read v Q' n' := by
  induction h with
  | nil => intro _ _; exact ⟨_, .base rfl rfl⟩
  | same => intro n hn; exact ⟨n, hn⟩
  | erase _ ih =>
      intro n hn
      obtain ⟨n', hn'⟩ := ih hn
      exact ⟨n', Read.cons_iff.mpr ⟨_, rfl, hn'⟩⟩
  | step _ hc hd _ ih =>
      intro n hn
      obtain ⟨d', hd', hdr⟩ := Read.cons_iff.mp hn
      rw [hd] at hd'
      cases hd'
      obtain ⟨n', hn'⟩ := ih hdr
      exact ⟨n', Read.cons_iff.mpr ⟨_, hc, hn'⟩⟩

/-! ### The identifier companion of the run -/

/-- Proof-only (round m374A): **the node at `p` has the identifier of its preimage in `Ω₀`**: `Ω₀`
    reads, in the same binding, a node at the place `P₀` whose run coordinates are `p`'s, with
    the same hidden-shared-loan identifier. -/
def Env.NodeEq₀_m374A (Ω₀ : Env) (p : Path) (n : Value) : Prop :=
  ∃ (b : BC.Binder) (r₀ : Value) (P₀ : PathElems) (n₀ : Value),
    Ω₀.bindings[p.pos]? = some (b, r₀) ∧ Read r₀ P₀ n₀ ∧
    Value.SwapCoord_m49w3 r₀ P₀ p.projs ∧ Value.hidShrId_m374A n₀ = Value.hidShrId_m374A n

/-- Proof-only (round m374A, m370I's `Env.RunNodeEq_m370I`): **the identifier companion of the
    run** from `Ω₀` to `u`: every readable node outside `Ω₀`'s current frame has the identifier of
    its run-coordinate preimage in `Ω₀` (`Env.NodeEq₀_m374A`), or lies at or below an arrival
    point (landed content). Both directions at once (the preimage is unique,
    `Value.SwapCoord_m49w3.det_m374A`): it strengthens m49's `Env.RunNodeCorr_m49w3` (hidden shared
    loans only, kind only). Run-local, like it. -/
def Env.RunNodeEq_m374A (Ω₀ u : Env) (A : Path → Prop) : Prop :=
  ∀ (p : Path) (n : Value), Ω₀.curFrame.bindings.length ≤ p.pos → EnvRead u p n →
    Env.NodeEq₀_m374A Ω₀ p n ∨ Env.BelowArrS_m49w3 Ω₀ A p

/-- At the phase entry every node is its own preimage. -/
theorem Env.RunNodeEq_m374A.refl (Ω₀ : Env) (A : Path → Prop) :
    Env.RunNodeEq_m374A Ω₀ Ω₀ A := by
  intro p n _ hr
  obtain ⟨b, r, hb, hrd⟩ := hr.binding_m47w3
  exact .inl ⟨b, r, p.projs, n, hb, hrd, Value.SwapCoord_m49w3.refl r hrd, rfl⟩

theorem Env.NodeEq₀_m374A.swap {Ω₀ : Env} {i : Nat} {L X : PathElems} {n : Value}
    (h : Env.NodeEq₀_m374A Ω₀ ⟨i, L ++ .deref :: X⟩ n) :
    Env.NodeEq₀_m374A Ω₀ ⟨i, L ++ .cycle :: X⟩ n :=
  let ⟨b, r₀, P₀, n₀, hb, hr, hc, hh⟩ := h
  ⟨b, r₀, P₀, n₀, hb, hr, hc.swap_m47w3, hh⟩

theorem Env.NodeEq₀_m374A.of_hid {Ω₀ : Env} {p : Path} {n n' : Value}
    (h : Env.NodeEq₀_m374A Ω₀ p n)
    (he : Value.hidShrId_m374A n' = Value.hidShrId_m374A n) : Env.NodeEq₀_m374A Ω₀ p n' :=
  let ⟨b, r₀, P₀, n₀, hb, hr, hc, hh⟩ := h
  ⟨b, r₀, P₀, n₀, hb, hr, hc, hh.trans he.symm⟩

/-- **A write keeps the companion** when the written value's nodes are, if outer, of `Ω₀` or at
    or below an arrival point: the nodes strictly above the place keep their identifier
    (`Write.hidShrId_cons_m374A`), the others are untouched. -/
theorem Env.RunNodeEq_m374A.write_gen {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunNodeEq_m374A Ω₀ u A) {π : Path} {new : Value} (hw : EnvWrite u π new u')
    (hnew : ∀ (S : PathElems) (n : Value), Ω₀.curFrame.bindings.length ≤ π.pos →
      Read new S n →
      Env.NodeEq₀_m374A Ω₀ ⟨π.pos, π.projs ++ S⟩ n ∨
        Env.BelowArrS_m49w3 Ω₀ A ⟨π.pos, π.projs ++ S⟩) :
    Env.RunNodeEq_m374A Ω₀ u' A := by
  intro p n hp hr
  obtain ⟨b, r, hb, hrd⟩ := hr.binding_m47w3
  by_cases hpp : p.pos = π.pos
  · obtain ⟨b₀, r₀, out, h0, h1, hwr⟩ := hw.binding_cases
    rw [hpp, h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases hwr.read_cases hrd with ⟨-, hs⟩ | ⟨S, hS, hs⟩ | ⟨S, -, hne, o, ho, hwo⟩
    · exact h p n hp (.of_binding_m47w3 (hpp ▸ h0) hs)
    · have hp' : p = ⟨π.pos, π.projs ++ S⟩ := by
        cases p
        simp_all
      rw [hp']
      exact hnew S n (hpp ▸ hp) hs
    · exact (h p o hp (.of_binding_m47w3 (hpp ▸ h0) ho)).imp_left fun h₀ =>
        h₀.of_hid (hwo.hidShrId_cons_m374A hne)
  · exact h p n hp (.of_binding_m47w3 ((hw.bindings_getElem?_ne hpp).symm.trans hb) hrd)

/-- **A landing write keeps the companion** when the written place, if outer, is at or below an
    arrival point. -/
theorem Env.RunNodeEq_m374A.write_landing {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunNodeEq_m374A Ω₀ u A) {π : Path} {new : Value} (hw : EnvWrite u π new u')
    (hπ : Ω₀.curFrame.bindings.length ≤ π.pos → Env.BelowArrS_m49w3 Ω₀ A π) :
    Env.RunNodeEq_m374A Ω₀ u' A :=
  h.write_gen hw fun _ _ hout _ => .inr ((hπ hout).of_prefix ⟨rfl, List.prefix_append _ _⟩)

/-- **A leaf write keeps the companion** (the written node has no child and the identifier of the
    node it replaces). -/
theorem Env.RunNodeEq_m374A.write_leaf {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunNodeEq_m374A Ω₀ u A) {π : Path} {old new : Value} (hr : EnvRead u π old)
    (hw : EnvWrite u π new u') (hc : ∀ e, new.childAt e = none)
    (hn : Value.hidShrId_m374A new = Value.hidShrId_m374A old) :
    Env.RunNodeEq_m374A Ω₀ u' A := by
  refine h.write_gen hw fun S n hout hs => ?_
  cases S with
  | nil =>
      obtain rfl := Read.det hs (.base rfl rfl)
      simp only [List.append_nil]
      exact (h π old hout hr).imp_left fun h₀ => h₀.of_hid hn
  | cons e S =>
      obtain ⟨c, hcn, -⟩ := Read.cons_iff.mp hs
      rw [hc e] at hcn
      cases hcn

/-- **An in-place rewrite keeps the companion**: the new node has the old one's children and
    identifier. -/
theorem Env.RunNodeEq_m374A.inPlace {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunNodeEq_m374A Ω₀ u A) {π : Path} {old new : Value} (hr : EnvRead u π old)
    (hw : EnvWrite u π new u') (hc : ∀ e, new.childAt e = old.childAt e)
    (hn : Value.hidShrId_m374A new = Value.hidShrId_m374A old) :
    Env.RunNodeEq_m374A Ω₀ u' A := by
  obtain ⟨b, r, hb, hrd⟩ := hr.binding_m47w3
  refine h.write_gen hw fun S n hout hs => ?_
  cases S with
  | nil =>
      obtain rfl := Read.det hs (.base rfl rfl)
      simp only [List.append_nil]
      exact (h π old hout hr).imp_left fun h₀ => h₀.of_hid hn
  | cons e S =>
      obtain ⟨c, hcn, hcr⟩ := Read.cons_iff.mp hs
      rw [hc e] at hcn
      exact h ⟨π.pos, π.projs ++ e :: S⟩ n hout
        (.of_binding_m47w3 hb (hrd.append (Read.cons_iff.mpr ⟨c, hcn, hcr⟩)))

/-- A node with a `deref` child is no hidden shared loan. -/
theorem Value.hidShrId_of_deref_m374A {v c : Value} (h : v.childAt .deref = some c) :
    Value.hidShrId_m374A v = none := by
  cases v with
  | shrLoan => simp [Value.childAt] at h
  | lit | fnPtr | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | var | tuple | variants | mutLoan | mutBorrow | pinnedMutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow
  | box | adt | bot | ifThenElse =>
      rfl

/-- A node with a mutable borrow identifier is no hidden shared loan. -/
theorem Value.hidShrId_of_mutBorrowId_m374A {n : Value} {ℓ : LoanId}
    (h : n.mutBorrowId = some ℓ) : Value.hidShrId_m374A n = none := by
  cases n with
  | shrLoan => simp [Value.mutBorrowId] at h
  | lit | fnPtr | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | var | tuple | variants | mutLoan | mutBorrow | pinnedMutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow
  | box | adt | bot | ifThenElse =>
      rfl

/-- **ReorgEnd-MutableBorrow-Cyclic (and its pinned twin) keeps the companion**: the content
    moves from the `deref` to the `cycle` edge (`Env.NodeEq₀_m374A.swap`,
    `Env.BelowArrS_m49w3.swap`), the loan becomes a cyclic loan (no hidden loan either). -/
theorem Env.RunNodeEq_m374A.mbCyclic {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunNodeEq_m374A Ω₀ u A) {π_b : Path} {π_l : PathElems} {ℓ : LoanId}
    {old new v_c v'_c cml : Value}
    (hc : Env.MbCyclic_m47w3 u u' π_b π_l ℓ old new v_c v'_c cml) :
    Env.RunNodeEq_m374A Ω₀ u' A := by
  obtain ⟨cv, cΑ, cα, cτ, cτs, hcmleq⟩ := hc.hcml
  obtain ⟨lv, lα₀, lα, lτ, lτs, hl⟩ := hc.hloan
  obtain ⟨b, r, hb, hrd⟩ := hc.hr.binding_m47w3
  refine h.write_gen hc.hw fun S n hout hs => ?_
  cases S with
  | nil =>
      obtain rfl := Read.det hs (.base rfl rfl)
      simp only [List.append_nil]
      exact (h π_b old hout hc.hr).imp_left fun h₀ => h₀.of_hid
        ((Value.hidShrId_of_mutBorrowId_m374A hc.hid).trans
          (Value.hidShrId_of_deref_m374A hc.hold).symm)
  | cons e S =>
      obtain ⟨c, hcn, hcr⟩ := Read.cons_iff.mp hs
      obtain ⟨rfl, rfl⟩ := hc.hnew e c hcn
      rcases hc.content_read hcr with ⟨rfl, rfl⟩ | ⟨n₀, hn₀, hn₀n⟩
      · have hu : EnvRead u ⟨π_b.pos, π_b.projs ++ .deref :: S⟩ (.mutLoan lv ℓ lα₀ lα lτ lτs) :=
          .of_binding_m47w3 hb (hrd.append (Read.cons_iff.mpr ⟨v_c, hc.hold, hl⟩))
        rcases h ⟨π_b.pos, π_b.projs ++ .deref :: S⟩ _ hout hu with h₀ | hbl
        · refine .inl (Env.NodeEq₀_m374A.swap (h₀.of_hid ?_))
          rw [hcmleq]
          rfl
        · exact .inr hbl.swap
      · have hh₀ : Value.hidShrId_m374A n = Value.hidShrId_m374A n₀ := by
          rcases hn₀n with rfl | ⟨Z, hZ, hwz⟩
          · rfl
          · exact hwz.hidShrId_cons_m374A hZ
        have hu : EnvRead u ⟨π_b.pos, π_b.projs ++ .deref :: S⟩ n₀ :=
          .of_binding_m47w3 hb (hrd.append (Read.cons_iff.mpr ⟨v_c, hc.hold, hn₀⟩))
        rcases h ⟨π_b.pos, π_b.projs ++ .deref :: S⟩ _ hout hu with h₀ | hbl
        · exact .inl (Env.NodeEq₀_m374A.swap (h₀.of_hid hh₀))
        · exact .inr hbl.swap

/-- The cyclic sets do not change an identifier. -/
theorem Value.hidShrId_eraseCyclicSets_m374A (v : Value) :
    Value.hidShrId_m374A v.eraseCyclicSets = Value.hidShrId_m374A v := by
  match v with
  | .shrLoan vis ℓ α w =>
      simp only [Value.eraseCyclicSets, Value.hidShrId_m374A_shrLoan]
  | .lit .. | .var .. | .tuple .. | .mutLoan .. | .mutBorrow .. | .pinnedMutBorrow ..
  | .cyclicMutLoan .. | .cyclicMutBorrow .. | .virtualMutLoan .. | .fakeMutLoan ..
  | .shrBorrow .. | .resBorrow .. | .activatedResBorrow .. | .cyclicResBorrow ..
  | .resLoan .. | .activatedResLoan .. | .cyclicResLoan .. | .box .. | .ifThenElse ..
  | .adt .. | .variants .. | .deadMutBorrow _ _ _ _ _ none | .deadMutBorrow _ _ _ _ _ (some _)
  | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _) | .bot none _
  | .bot (some _) _ | .fnPtr .. => rfl

/-- **The companion up to the stored cyclic sets.** -/
theorem Env.RunNodeEq_m374A.cyclicSetsEq {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunNodeEq_m374A Ω₀ u A) (heq : Env.CyclicSetsEq u u') :
    Env.RunNodeEq_m374A Ω₀ u' A := by
  intro p n hp hr
  obtain ⟨v, hv, he⟩ := hr.cyclicSetsEq heq.symm
  refine (h p v hp hv).imp_left fun h₀ => h₀.of_hid ?_
  rw [← Value.hidShrId_eraseCyclicSets_m374A v, ← he, Value.hidShrId_eraseCyclicSets_m374A]

/-- No child: a dead borrow without content. -/
theorem Value.dmb_childAt_m374A {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (e : PathElem) : (Value.deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c none).childAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]

/-- **A step of a well-formed source keeps the identifier companion** for the run's arrival
    points (`Env.ArrK_m48w3`), given the run invariant at the source (the case split of
    `DirectReorgEnd.nodeCorr_m49w3`). -/
theorem DirectReorgEnd.nodeEq_m374A {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Ω₀ u u' : Env} (hstep : DirectReorgEnd D Δ K u u') (h : Env.RunInv_m48w3 K Ω₀ u)
    (hn : Env.RunNodeEq_m374A Ω₀ u (Env.ArrK_m48w3 K Ω₀))
    (hwf : Env.WellFormed D Δ K u true) :
    Env.RunNodeEq_m374A Ω₀ u' (Env.ArrK_m48w3 K Ω₀) := by
  cases hstep with
  | @deadMutBorrow _ _ _ _ _ _ v? hr hw =>
      refine hn.inPlace hr hw (fun e => ?_) rfl
      cases v? with
      | none =>
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
      | some w =>
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  | pinnedMutBorrowReset hr _ hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | @deadShrBorrow _ _ _ _ v? hr hw =>
      refine hn.inPlace hr hw (fun e => ?_) rfl
      cases v? with
      | none =>
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
      | some w =>
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  | shrBorrowKeep hr _ _ hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | shrBorrowKill hr _ hw =>
      exact hn.write_leaf hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | shrLoan hr _ hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (by simp only [Value.hidShrId_m374A_shrLoan])
  | mutBorrowKeep hr _ _ hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | mutBorrowKill hrb hrl _ hdead _ hw₁ _ _ _ hw₂ =>
      exact (hn.write_leaf hrb hw₁ Value.dmb_childAt_m374A rfl).write_landing hw₂
        fun hout => h.1.landing_arrK_m48w3 hrl hrl.mutLoanHead_m47w3 hdead hout
  | virtualMutLoan hrl hdead _ _ _ _ hw =>
      exact hn.write_landing hw fun hout => h.1.landing_arrK_m48w3 hrl hrl.vmlHead_m47w3 hdead hout
  | fakeMutLoan hr _ hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | cyclicMutBorrowKeep hr hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | cyclicMutLoan hr _ hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | mutBorrowCyclic hrb hrl _ _ hwc hw =>
      exact hn.mbCyclic (Env.MbCyclic_m47w3.ofRule_m49w3 hrb hrl rfl hwc hw)
  | pinnedMutBorrowKill hrb hrl _ hdead _ hw₁ _ _ _ hw₂ =>
      exact (hn.write_leaf hrb hw₁ Value.dmb_childAt_m374A rfl).write_landing hw₂
        fun hout => h.1.landing_arrK_m48w3 hrl hrl.mutLoanHead_m47w3 hdead hout
  | pinnedMutBorrowCyclic hrb hrl _ _ hwc hw =>
      exact hn.mbCyclic (Env.MbCyclic_m47w3.ofRule_m49w3 hrb hrl rfl hwc hw)
  | cyclicMutBorrow hrb hrl hdis hw₁ _ _ _ hw₂ =>
      refine (hn.write_leaf hrb hw₁ Value.dmb_childAt_m374A rfl).write_landing hw₂
        fun hout => ?_
      rcases h.2.1 _ _ _ _ _ _ _ hout hrl with ⟨q, n, hq, hn', hqp⟩ | hbl
      · obtain rfl := hwf.borrowUnique hrb hq rfl hn'
        exact absurd ⟨hqp.1, (List.prefix_append _ _).trans hqp.2⟩ hdis.1
      · exact hbl
  | resBorrowKeep hr _ _ hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | resBorrowActivate hrl hrb hdead _ _ _ _ _ _ _ _ _ _ _ hw₁ hw₂ =>
      exact (hn.write_landing hw₁ fun hout => h.1.landing_arrK_m48w3 hrl
          (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, .inl rfl⟩)) hdead hout).write_landing
        hw₂ fun hout => h.1.landing_arrK_m48w3 hrb
          (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))) hdead hout
  | resBorrowCyclic hrl _ hdead _ _ _ _ _ _ _ _ hw =>
      exact hn.write_landing hw fun hout => h.1.landing_arrK_m48w3 hrl
        (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, .inl rfl⟩)) hdead hout
  | cyclicResBorrow hrl hrb hdis _ _ _ hw₁ hw₂ =>
      refine (hn.write_leaf hrl hw₁ (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl).write_landing hw₂ fun hout => ?_
      rcases h.2.2 _ _ _ hout hrb rfl with ⟨q, m, hq, hm, hqp⟩ | hbl
      · obtain rfl := hwf.loanUnique hrl hq rfl (Value.loanId_of_crlId_m48w3 hm)
        exact absurd ⟨hqp.1, (List.prefix_append _ _).trans hqp.2⟩ hdis.1
      · exact hbl
  | cyclicResBorrowMutReturn hrl _ hdead _ _ _ _ _ _ _ hw =>
      exact hn.write_landing hw fun hout => h.1.landing_arrK_m48w3 hrl
        (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))) hdead hout
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | activatedResBorrow hr _ _ hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | resLoanKeep hr _ _ hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | activatedResLoan hr _ _ hw =>
      exact hn.inPlace hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        rfl
  | enlargeCyclicSets he =>
      exact hn.cyclicSetsEq he.cyclicSetsEq

/-- **The batch of hard shared borrows keeps the companion** (leaf writes over shared borrows). -/
theorem ShrEnvEnd.nodeEq_m374A {K : BC.LftCtx} {Ω₀ u u' : Env} {A : Path → Prop}
    (hs : ShrEnvEnd K u u') (h : Env.RunNodeEq_m374A Ω₀ u A) : Env.RunNodeEq_m374A Ω₀ u' A := by
  induction hs with
  | refl => exact h
  | tail _ hlast ih =>
      cases hlast with
      | kill hr _ hw =>
          exact ih.write_leaf hr hw (fun e => by
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
            rfl

/-- **A checked run keeps the run invariant and the companion** (each step's source is well
    formed). -/
theorem ReorgEnd.Checked.nodeEq_m374A {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Ω₀ s t : Env} (hc : ReorgEnd.Checked D Δ K s t) (h : Env.RunInv_m48w3 K Ω₀ s)
    (hn : Env.RunNodeEq_m374A Ω₀ s (Env.ArrK_m48w3 K Ω₀)) :
    Env.RunInv_m48w3 K Ω₀ t ∧ Env.RunNodeEq_m374A Ω₀ t (Env.ArrK_m48w3 K Ω₀) := by
  induction hc with
  | refl => exact ⟨h, hn⟩
  | tail _ hst ih =>
      obtain ⟨hwf, -, hstep, -⟩ := hst
      exact ⟨hstep.runInv_m48w3 ih.1 hwf, hstep.nodeEq_m374A ih.1 ih.2 hwf⟩

/-- The metadata End keeps the identifiers (EndValue-SharedLoan keeps the visibility and the
    identifier). -/
theorem Value.EndLifetimes.hidShrId_m374A {D : BC.DeclCtx} {Γ : BC.LftCtx} {r r' : Value}
    (h : Value.EndLifetimes D Γ r r') : Value.hidShrId_m374A r' = Value.hidShrId_m374A r := by
  cases h with
  | shrLoan h₁ h₂ =>
      subst h₁ h₂
      simp only [Value.hidShrId_m374A_shrLoan]
  | lit | var | mutLoan | cyclicMutLoan | fakeMutLoan | shrBorrow | deadShrBorrowNone
  | deadShrBorrowSome | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | box | botNone | botSome | tuple | variants | mutBorrow
  | deadMutBorrowNone | deadMutBorrowSome | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | adt | cons | fnPtr | ifThenElse =>
      subst_vars
      rfl

/-- **The metadata End keeps the identifier companion** (same places). -/
theorem Env.RunNodeEq_m374A.endLifetimes_m374A {D : BC.DeclCtx} {Γk : BC.LftCtx}
    {Ω₀ Ω_f Ω' : Env} {A : Path → Prop} (h : Env.RunNodeEq_m374A Ω₀ Ω_f A)
    (hmeta : Env.EndLifetimes D Γk Ω_f Ω') : Env.RunNodeEq_m374A Ω₀ Ω' A := by
  intro p n hp hr
  obtain ⟨b', r', hb', hrd⟩ := hr.binding_m47w3
  obtain ⟨⟨b₀, r₀⟩, hsrc, -, hR⟩ := List.Forall₂.exists_of_getElem?_right hmeta.2.1 hb'
  obtain ⟨m₀, hm₀, hrel⟩ := Value.EndLifetimes.read_back_tu p.projs hR hrd
  exact (h p m₀ hp (.of_binding_m47w3 hsrc hm₀)).imp_left fun h₀ => h₀.of_hid hrel.hidShrId_m374A

/-- **The identifier companion along a strict prefix of the minimal arrival image**: the
    companion at the run's last state, read at a binding of `Ω₀` outside its current frame, gives
    `Value.HidEqAlong_m374A` along any `Q` no strict prefix of which is at or below an arrival
    point. -/
theorem Env.RunNodeEq_m374A.hidEqAlong_m374A {Ω₀ u : Env} {A : Path → Prop}
    (h : Env.RunNodeEq_m374A Ω₀ u A) {j : Nat} {b b₀ : BC.Binder} {r r₀ : Value}
    {Q : PathElems} (hout : Ω₀.curFrame.bindings.length ≤ j)
    (hb : u.bindings[j]? = some (b, r)) (hb₀ : Ω₀.bindings[j]? = some (b₀, r₀))
    (hmin : ∀ Y : PathElems, Y <+: Q → Y ≠ Q → ¬ Env.BelowArrS_m49w3 Ω₀ A ⟨j, Y⟩) :
    Value.HidEqAlong_m374A r₀ r Q := by
  intro X₀ Y n₀ n hs hY hne hr₀ hr
  rcases h ⟨j, Y⟩ n hout (.of_binding_m47w3 hb hr) with ⟨b', r₀', P₀, m₀, hb', hm₀, hs', he⟩ |
    hbel
  · change Ω₀.bindings[j]? = some (b', r₀') at hb'
    rw [hb₀] at hb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    obtain rfl := hs.det_m374A hs'
    obtain rfl := Read.det hm₀ hr₀
    exact he
  · exact absurd hbel (hmin Y hY hne)

end BorrowCheck.LLBCA

end
