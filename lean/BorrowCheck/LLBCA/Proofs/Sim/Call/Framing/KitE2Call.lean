module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2OuterPerm
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Transfers
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitValue
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitSteps

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The E2 family at the Call producers (round 10, `kitTODO` elimination)

Proof-only. `reports/bc3-hcs-design-v17.md` R27.27 §2 (priority 2: the generic transfers), R27.29 §4
(round 10, w1). The Call producers (entry, destination, output, free, `Rv-New`) move subtrees
between visible positions of the current frame and the held prefix; they keep every subject of
`dead_forms_outer` and `pinned_dead_forms` with its content, promise and class. This file gives:

* the value-level form of "entering a pinned content" (a read of a `Value.PinnedOrCyclicNode`,
  `Sim/Environment/E2Core.lean`, the body of `Env.EntersPinnedContent`) and its behaviour along a
  visible prefix (`Value.entersPinnedIn_append_cE2`);
* **the subtree correspondence** `Env.corr_cE2`: a target position and a source position reading
  the same node through visible prefixes have the same reads below, the same chain exemption
  and the same pinned-content status;
* writes at a visible path (`Write.corr_cE2`): every read of the target is outside the written
  subtree (with the same exemption and status), below it, or strictly above it (and then enters no
  pinned content);
* **the transfer** `Env.e2Outer_pinned_of_corr_cE2`: the target's `dead_forms_outer` and
  `pinned_dead_forms` from the source's, given a correspondence of their subjects.

The suffix `_cE2` avoids clashes with other workers' helpers. -/

/-! ### Blocking nodes and visibility -/

/-- A visible path continues through no node stopping E2's image: a pinned or cyclic mutable
    borrow (`Value.PinnedOrCyclicNode`), or a folded ADT value. -/
theorem Value.not_e2Blocker_of_visible_cE2 {x : Value} {e : PathElem} {R : PathElems}
    (h : x.VisibleAlong (e :: R)) :
    ¬ (x.PinnedOrCyclicNode ∨ ∃ T n hdr τs vs ηs ζ φ, x = .adt T n false hdr τs vs ηs ζ φ) := by
  rintro ((⟨ℓ, α₀, β, τ_p_0, τ_p, τ_c, v, rfl⟩ | ⟨ℓ, Α_c, β, τ_p_0, τ_c_0, τ_p, τ_c, v, rfl⟩) |
    ⟨T, n, hdr, τs, vs, ηs, ζ, φ, rfl⟩)
  · simp [Value.VisibleAlong] at h
  · simp [Value.VisibleAlong] at h
  · cases e with
    | field i => simp [Value.VisibleAlong] at h
    | _ => simp [Value.VisibleAlong] at h

/-- A strict prefix of a visible path reads no blocking node. -/
theorem Value.not_e2Blocker_of_visible_prefix_cE2 {root y : Value} {P₁ R : PathElems}
    {e : PathElem} (hv : root.VisibleAlong (P₁ ++ e :: R)) (hr : Read root P₁ y) :
    ¬ (y.PinnedOrCyclicNode ∨ ∃ T n hdr τs vs ηs ζ φ, y = .adt T n false hdr τs vs ηs ζ φ) :=
  Value.not_e2Blocker_of_visible_cE2 (Value.visibleAlong_append_read hv hr)

/-- Reading below a node read at `A`. -/
theorem Read.append_iff_cE2 {root u x : Value} {A S : PathElems} (hr : Read root A u) :
    Read root (A ++ S) x ↔ Read u S x := by
  constructor
  · intro h
    obtain ⟨m, hm, hmx⟩ := Read.split h
    obtain rfl := Read.det hm hr
    exact hmx
  · exact hr.append

/-! ### Entering a pinned content, value level -/

/-- `Env.EntersPinnedContent` at the binding: the projections enter the content of a pinned or
    cyclic mutable borrow (`Value.PinnedOrCyclicNode`) of its root. -/
theorem Env.entersPinnedContent_iff_cE2 {Ω : Env} {π : Path} :
    Ω.EntersPinnedContent π ↔
      ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
        ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u : Value),
          π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧ u.PinnedOrCyclicNode := by
  constructor
  · rintro ⟨b, root, P₁, e, P₂, u, hb, hp, hr, hu⟩
    exact ⟨b, root, hb, P₁, e, P₂, u, hp, hr, hu⟩
  · rintro ⟨b, root, hb, P₁, e, P₂, u, hp, hr, hu⟩
    exact ⟨b, root, P₁, e, P₂, u, hb, hp, hr, hu⟩

/-- **Entering a pinned content along a visible prefix** is entering it below the prefix. -/
theorem Value.entersPinnedIn_append_cE2 {root u : Value} {A S : PathElems} (hr : Read root A u)
    (hv : root.VisibleAlong A) :
    (∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (x : Value),
        A ++ S = P₁ ++ e :: P₂ ∧ Read root P₁ x ∧ x.PinnedOrCyclicNode) ↔
      ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (x : Value),
        S = P₁ ++ e :: P₂ ∧ Read u P₁ x ∧ x.PinnedOrCyclicNode := by
  constructor
  · rintro ⟨P₁, e, P₂, x, hQ, hx, hpx⟩
    rcases List.append_eq_append_iff.mp hQ.symm with ⟨a', hA, hS⟩ | ⟨c', hP, hS⟩
    · cases a' with
      | nil =>
          simp only [List.append_nil] at hA
          subst hA
          obtain rfl := Read.det hx hr
          exact ⟨[], e, P₂, x, by simpa using hS.symm, .base rfl rfl, hpx⟩
      | cons e' a'' =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, -⟩ := hS
          subst hA
          exact absurd (.inl hpx) (Value.not_e2Blocker_of_visible_prefix_cE2 hv hx)
    · subst hP
      exact ⟨c', e, P₂, x, hS, (Read.append_iff_cE2 hr).mp hx, hpx⟩
  · rintro ⟨P₁, e, P₂, x, hS, hx, hpx⟩
    exact ⟨A ++ P₁, e, P₂, x, by rw [hS, List.append_assoc], hr.append hx, hpx⟩

/-! ### The subtree correspondence -/

/-- **The subtree correspondence.** A target position `π'` and a source position `π` reading the
    same node `u` through visible prefixes `A'`, `A` and continuing along the same `S` have the same
    reads, the same chain exemption (when the chains agree) and the same pinned-content status. -/
theorem Env.corr_cE2 {Ω Ω' : Env} {π π' : Path} {b b' : Binder} {root root' u : Value}
    {A A' S : PathElems}
    (hb : Ω.bindings[π.pos]? = some (b, root)) (hb' : Ω'.bindings[π'.pos]? = some (b', root'))
    (hπ : π.projs = A ++ S) (hπ' : π'.projs = A' ++ S)
    (hr : Read root A u) (hr' : Read root' A' u)
    (hv : root.VisibleAlong A) (hv' : root'.VisibleAlong A')
    (hch : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀) :
    (∀ x, EnvRead Ω' π' x ↔ EnvRead Ω π x) ∧
    (∀ α₀, Ω'.InsideFoldedHidingChain π' α₀ ↔ Ω.InsideFoldedHidingChain π α₀) ∧
    (Ω'.EntersPinnedContent π' ↔ Ω.EntersPinnedContent π) := by
  refine ⟨fun x => ?_, fun α₀ => ?_, ?_⟩
  · rw [EnvRead.iff_bindings, EnvRead.iff_bindings]
    constructor
    · rintro ⟨b₁, v₁, hb₁, hrd⟩
      rw [hb'] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      rw [hπ'] at hrd
      have h : Read root π.projs x := by
        rw [hπ]
        exact (Read.append_iff_cE2 hr).mpr ((Read.append_iff_cE2 hr').mp hrd)
      exact ⟨b, root, hb, h⟩
    · rintro ⟨b₁, v₁, hb₁, hrd⟩
      rw [hb] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      rw [hπ] at hrd
      have h : Read root' π'.projs x := by
        rw [hπ']
        exact (Read.append_iff_cE2 hr').mpr ((Read.append_iff_cE2 hr).mp hrd)
      exact ⟨b', root', hb', h⟩
  · rw [Env.insideFoldedHidingChain_iff_value, Env.insideFoldedHidingChain_iff_value, hch α₀]
    constructor
    · rintro ⟨b₁, v₁, hb₁, hin⟩
      rw [hb'] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      rw [hπ'] at hin
      have h : root.InsideFoldedHidingIn α₀ (Env.chain Ω α₀) π.projs := by
        rw [hπ]
        exact (Value.InsideFoldedHidingIn.append_iff hr hv).mpr
          ((Value.InsideFoldedHidingIn.append_iff hr' hv').mp hin)
      exact ⟨b, root, hb, h⟩
    · rintro ⟨b₁, v₁, hb₁, hin⟩
      rw [hb] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      rw [hπ] at hin
      have h : root'.InsideFoldedHidingIn α₀ (Env.chain Ω α₀) π'.projs := by
        rw [hπ']
        exact (Value.InsideFoldedHidingIn.append_iff hr' hv').mpr
          ((Value.InsideFoldedHidingIn.append_iff hr hv).mp hin)
      exact ⟨b', root', hb', h⟩
  · rw [Env.entersPinnedContent_iff_cE2, Env.entersPinnedContent_iff_cE2]
    constructor
    · rintro ⟨b₁, v₁, hb₁, hin⟩
      rw [hb'] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      rw [hπ'] at hin
      have h : ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (x : Value),
          π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ x ∧ x.PinnedOrCyclicNode := by
        rw [hπ]
        exact (Value.entersPinnedIn_append_cE2 hr hv).mpr
          ((Value.entersPinnedIn_append_cE2 hr' hv').mp hin)
      exact ⟨b, root, hb, h⟩
    · rintro ⟨b₁, v₁, hb₁, hin⟩
      rw [hb] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      rw [hπ] at hin
      have h : ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (x : Value),
          π'.projs = P₁ ++ e :: P₂ ∧ Read root' P₁ x ∧ x.PinnedOrCyclicNode := by
        rw [hπ']
        exact (Value.entersPinnedIn_append_cE2 hr' hv').mpr
          ((Value.entersPinnedIn_append_cE2 hr hv).mp hin)
      exact ⟨b', root', hb', h⟩

/-- The correspondence of a binding with itself (an unchanged binding at a shifted position). -/
theorem Env.corr_same_cE2 {Ω Ω' : Env} {π π' : Path} {b b' : Binder} {root : Value}
    (hb : Ω.bindings[π.pos]? = some (b, root)) (hb' : Ω'.bindings[π'.pos]? = some (b', root))
    (hπ : π'.projs = π.projs) (hch : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀) :
    (∀ x, EnvRead Ω' π' x ↔ EnvRead Ω π x) ∧
    (∀ α₀, Ω'.InsideFoldedHidingChain π' α₀ ↔ Ω.InsideFoldedHidingChain π α₀) ∧
    (Ω'.EntersPinnedContent π' ↔ Ω.EntersPinnedContent π) :=
  Env.corr_cE2 (A := []) (A' := []) (S := π.projs) hb hb' rfl (by rw [hπ]; rfl) (.base rfl rfl)
    (.base rfl rfl) (Value.visibleAlong_nil _) (Value.visibleAlong_nil _) hch

/-! ### Writes at a visible path -/

/-- **Reads of the target of a write at a visible path.** A read at `Q` of the written value
    `root'` is
    * outside the written subtree: the same read, chain exemption (in every chain) and
      pinned-content status in `root`;
    * below it, at `P ++ S`: a read of `nt` at `S`, `root'` being visible along `P`;
    * strictly above it: `Q` enters no pinned content of `root'`. -/
theorem Write.corr_cE2 {root root' nt x : Value} {P Q : PathElems} (hw : Write root P nt root')
    (hv : root.VisibleAlong P) (hrx : Read root' Q x) :
    (PathElems.Disjoint P Q ∧ Read root Q x ∧
      (∀ α₀ ch, root'.InsideFoldedHidingIn α₀ ch Q ↔ root.InsideFoldedHidingIn α₀ ch Q) ∧
      ((∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u : Value),
          Q = P₁ ++ e :: P₂ ∧ Read root' P₁ u ∧ u.PinnedOrCyclicNode) ↔
        ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u : Value),
          Q = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧ u.PinnedOrCyclicNode)) ∨
    (∃ S, Q = P ++ S ∧ Read nt S x ∧ root'.VisibleAlong P ∧ Read root' P nt) ∨
    (∃ S, P = Q ++ S ∧ S ≠ [] ∧ ¬ ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u : Value),
      Q = P₁ ++ e :: P₂ ∧ Read root' P₁ u ∧ u.PinnedOrCyclicNode) := by
  have hv' : root'.VisibleAlong P :=
    (Write.visibleAlong_iff hw P fun e S h => by simpa using congrArg List.length h).mpr hv
  /- A blocking node at a prefix `P₁` of `Q` with `P₁ ++ e :: R = Q`, `Q` disjoint from `P`, is
     read in `root` and `root'` alike. -/
  have hpre : PathElems.Disjoint P Q → ∀ (P₁ R : PathElems) (e : PathElem) (y : Value),
      Q = P₁ ++ e :: R →
      (y.PinnedOrCyclicNode ∨ ∃ T n hdr τs vs ηs ζ φ, y = .adt T n false hdr τs vs ηs ζ φ) →
      (Read root' P₁ y ↔ Read root P₁ y) := by
    intro hd P₁ R e y hQ hy
    by_cases hd₁ : PathElems.Disjoint P P₁
    · exact Write.read_disjoint_value hw hd₁
    · have hpp : P₁ <+: P := by
        by_contra hn
        have hP : P <+: P₁ := by
          by_contra hn'
          exact hd₁ ⟨hn', hn⟩
        exact hd.1 (hP.trans ⟨e :: R, hQ.symm⟩)
      obtain ⟨T, hT⟩ := hpp
      cases T with
      | nil =>
          simp only [List.append_nil] at hT
          subst hT
          exact absurd ⟨e :: R, hQ.symm⟩ hd.1
      | cons e' T =>
          subst hT
          constructor
          · intro h
            exact absurd hy (Value.not_e2Blocker_of_visible_prefix_cE2 hv' h)
          · intro h
            exact absurd hy (Value.not_e2Blocker_of_visible_prefix_cE2 hv h)
  rcases hw.read_cases hrx with ⟨hd, hrd⟩ | ⟨S, rfl, hn⟩ | ⟨S, hP, hS, old, -, -⟩
  · refine .inl ⟨hd, hrd, fun α₀ ch => ?_, ?_⟩
    · constructor
      · rintro ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrd', hη⟩
        exact ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hQ,
          (hpre hd Q_f S' e _ hQ (.inr ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl⟩)).mp hrd', hη⟩
      · rintro ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrd', hη⟩
        exact ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hQ,
          (hpre hd Q_f S' e _ hQ (.inr ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl⟩)).mpr hrd', hη⟩
    · constructor
      · rintro ⟨P₁, e, P₂, u, hQ, hu, hpu⟩
        exact ⟨P₁, e, P₂, u, hQ, (hpre hd P₁ P₂ e u hQ (.inl hpu)).mp hu, hpu⟩
      · rintro ⟨P₁, e, P₂, u, hQ, hu, hpu⟩
        exact ⟨P₁, e, P₂, u, hQ, (hpre hd P₁ P₂ e u hQ (.inl hpu)).mpr hu, hpu⟩
  · exact .inr (.inl ⟨S, rfl, hn, hv', Write.readback hw⟩)
  · refine .inr (.inr ⟨S, hP, hS, ?_⟩)
    rintro ⟨P₁, e, P₂, u, hQ, hu, hpu⟩
    subst hQ
    have hv'' : root'.VisibleAlong (P₁ ++ e :: (P₂ ++ S)) := by
      rw [hP] at hv'
      simpa [List.append_assoc] using hv'
    exact Value.not_e2Blocker_of_visible_prefix_cE2 hv'' hu (.inl hpu)

/-! ### A write at a visible path of the current frame, with a value pushed -/

/-- The bindings of `Env.consAnon h (Ω.update i r)`, past the head. -/
theorem Env.consAnon_update_getElem?_cE2 {Ω : Env} {i j : Nat} {b : Binder} {root r h : Value}
    (hi : Ω.bindings[i]? = some (b, root)) :
    (Env.consAnon h (Ω.update i r)).bindings[j + 1]? =
      if j = i then some (b, r) else Ω.bindings[j]? := by
  rw [Env.bindings_consAnon, List.getElem?_cons_succ, Env.bindings_update Ω i r hi,
    List.getElem?_set]
  by_cases hj : j = i
  · subst hj
    simp [(List.getElem?_eq_some_iff.mp hi).1]
  · simp [Ne.symm hj, hj]

/-- **The subjects of a write at a visible path `P` of a current-frame binding `i` of `Ω`, with a
    value `h'` pushed** (Eval-Assign at the caller's destination, the move of the output, `free`):
    every target subject outside the current frame or entering a pinned content is a subject of the
    source `E` (whose bindings are those of `Ω` shifted by `o`, plus the sources of `h'` and of the
    written value `nt`), with the same exemption and status. -/
theorem Env.e2Corr_writeHead_cE2 {Ω E : Env} {o i : Nat} {b : Binder}
    {root root' nt h' : Value} {P : PathElems}
    (hΩb : ∀ j, E.bindings[j + o]? = Ω.bindings[j]?)
    (hcurE : E.curFrame.bindings.length = Ω.curFrame.bindings.length + o)
    (hi : Ω.bindings[i]? = some (b, root)) (hicur : i < Ω.curFrame.bindings.length)
    (hw : Write root P nt root') (hv : root.VisibleAlong P)
    (hch : ∀ α₀, Env.chain (Env.consAnon h' (Ω.update i root')) α₀ = Env.chain E α₀)
    (hhead : ∃ (p : Nat) (bh : Binder) (rh : Value) (A : PathElems),
      E.bindings[p]? = some (bh, rh) ∧ Read rh A h' ∧ rh.VisibleAlong A)
    (hnt : (∃ (p : Nat) (bn : Binder) (rn : Value) (A : PathElems),
        E.bindings[p]? = some (bn, rn) ∧ Read rn A nt ∧ rn.VisibleAlong A) ∨
      ∀ S ℓ α₀ τ_p_0 τ_p w, ¬ Read nt S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      EnvRead (Env.consAnon h' (Ω.update i root')) π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ (Env.consAnon h' (Ω.update i root')).InsideFoldedHidingChain π' α₀ →
      ((Env.consAnon h' (Ω.update i root')).OutsideCurFrame π' ∨
        (Env.consAnon h' (Ω.update i root')).EntersPinnedContent π') →
      ∃ π, EnvRead E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ E.InsideFoldedHidingChain π α₀ ∧
        ((Env.consAnon h' (Ω.update i root')).OutsideCurFrame π' → E.OutsideCurFrame π) ∧
        ((Env.consAnon h' (Ω.update i root')).EntersPinnedContent π' → E.EntersPinnedContent π) := by
  set E' := Env.consAnon h' (Ω.update i root') with hE'
  have hcur' : E'.curFrame.bindings.length = Ω.curFrame.bindings.length + 1 := by
    rw [hE', Env.curFrame_consAnon]
    simp only [Env.consAnon, Env.bindings_cons_binding, List.length_cons]
    rw [Env.curFrame_bindings_length_update]
  /- A corresponding source position gives the conclusion. -/
  have fin : ∀ (π' π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      ((∀ x, EnvRead E' π' x ↔ EnvRead E π x) ∧
        (∀ α₀, E'.InsideFoldedHidingChain π' α₀ ↔ E.InsideFoldedHidingChain π α₀) ∧
        (E'.EntersPinnedContent π' ↔ E.EntersPinnedContent π)) →
      (E'.OutsideCurFrame π' → E.OutsideCurFrame π) →
      EnvRead E' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → ¬ E'.InsideFoldedHidingChain π' α₀ →
      ∃ π, EnvRead E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ E.InsideFoldedHidingChain π α₀ ∧
        (E'.OutsideCurFrame π' → E.OutsideCurFrame π) ∧
        (E'.EntersPinnedContent π' → E.EntersPinnedContent π) :=
    fun π' π ℓ α₀ τ_p_0 τ_p w hc ho hr hex =>
      ⟨π, (hc.1 _).mp hr, fun h => hex ((hc.2.1 α₀).mpr h), ho, hc.2.2.mp⟩
  intro π' ℓ α₀ τ_p_0 τ_p w hr hex hcond
  obtain ⟨k, Q⟩ := π'
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  cases k with
  | zero =>
      have hnout : ¬ E'.OutsideCurFrame ⟨0, Q⟩ := by
        unfold Env.OutsideCurFrame
        rw [hcur']
        simp only
        omega
      rw [hE', Env.bindings_consAnon, List.getElem?_cons_zero] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      obtain ⟨p, bh, rh, A, hp, hrA, hvA⟩ := hhead
      exact fin _ ⟨p, A ++ Q⟩ ℓ α₀ τ_p_0 τ_p w
        (Env.corr_cE2 (A := A) (A' := []) (S := Q) hp (by rfl) rfl rfl hrA (.base rfl rfl) hvA
          (Value.visibleAlong_nil _) hch)
        (fun h => absurd h hnout) hr hex
  | succ j =>
      rw [hE', Env.consAnon_update_getElem?_cE2 hi] at hb₁
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl] at hb₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
        have hnout : ¬ E'.OutsideCurFrame ⟨j + 1, Q⟩ := by
          unfold Env.OutsideCurFrame
          rw [hcur']
          simp only
          omega
        have hbE : E.bindings[j + o]? = some (b, root) := (hΩb j).trans hi
        have hbE' : E'.bindings[j + 1]? = some (b, root') := by
          rw [hE', Env.consAnon_update_getElem?_cE2 hi, if_pos rfl]
        rcases Write.corr_cE2 hw hv hrd with ⟨-, hrd₀, hifh, hent⟩ | ⟨S, rfl, hn, hv', hrP⟩ |
            ⟨S, -, -, hnent⟩
        · refine ⟨⟨j + o, Q⟩, EnvRead.iff_bindings.mpr ⟨b, root, hbE, hrd₀⟩, fun h => hex ?_,
            fun h => absurd h hnout, fun h => ?_⟩
          · rw [Env.insideFoldedHidingChain_iff_value] at h ⊢
            obtain ⟨b₂, v₂, hb₂, hin⟩ := h
            simp only at hb₂
            rw [hbE] at hb₂
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
            exact ⟨b, root', hbE', by rw [hch α₀]; exact (hifh α₀ _).mpr hin⟩
          · rw [Env.entersPinnedContent_iff_cE2] at h ⊢
            obtain ⟨b₂, v₂, hb₂, hin⟩ := h
            simp only at hb₂
            rw [hbE'] at hb₂
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
            exact ⟨b, root, hbE, hent.mp hin⟩
        · rcases hnt with ⟨p, bn, rn, A, hp, hrA, hvA⟩ | hleaf
          · exact fin _ ⟨p, A ++ S⟩ ℓ α₀ τ_p_0 τ_p w
              (Env.corr_cE2 (A := A) (A' := P) (S := S) hp hbE' rfl rfl hrA hrP hvA hv' hch)
              (fun h => absurd h hnout) hr hex
          · exact absurd hn (hleaf S ℓ α₀ τ_p_0 τ_p w)
        · exfalso
          rcases hcond with h | h
          · exact hnout h
          · rw [Env.entersPinnedContent_iff_cE2] at h
            obtain ⟨b₂, v₂, hb₂, hin⟩ := h
            simp only at hb₂
            rw [hbE'] at hb₂
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
            exact hnent hin
      · rw [if_neg hj] at hb₁
        have hbE : E.bindings[j + o]? = some (b₁, v₁) := (hΩb j).trans hb₁
        have hbE' : E'.bindings[j + 1]? = some (b₁, v₁) := by
          rw [hE', Env.consAnon_update_getElem?_cE2 hi, if_neg hj]
          exact hb₁
        exact fin _ ⟨j + o, Q⟩ ℓ α₀ τ_p_0 τ_p w (Env.corr_same_cE2 hbE hbE' rfl hch)
          (fun h => by
            unfold Env.OutsideCurFrame at h ⊢
            rw [hcur'] at h
            rw [hcurE]
            simp only at h ⊢
            omega) hr hex

/-- `Env.e2Corr_writeHead_cE2` for an environment write at a visible path of the current frame. -/
theorem Env.e2Corr_envWriteHead_cE2 {Ω E Ω₁ : Env} {o : Nat} {π : Path} {nt h' : Value}
    (hΩb : ∀ j, E.bindings[j + o]? = Ω.bindings[j]?)
    (hcurE : E.curFrame.bindings.length = Ω.curFrame.bindings.length + o)
    (hw : EnvWrite Ω π nt Ω₁) (hvis : Ω.VisiblePath π)
    (hicur : π.pos < Ω.curFrame.bindings.length)
    (hch : ∀ α₀, Env.chain (Env.consAnon h' Ω₁) α₀ = Env.chain E α₀)
    (hhead : ∃ (p : Nat) (bh : Binder) (rh : Value) (A : PathElems),
      E.bindings[p]? = some (bh, rh) ∧ Read rh A h' ∧ rh.VisibleAlong A)
    (hnt : (∃ (p : Nat) (bn : Binder) (rn : Value) (A : PathElems),
        E.bindings[p]? = some (bn, rn) ∧ Read rn A nt ∧ rn.VisibleAlong A) ∨
      ∀ S ℓ α₀ τ_p_0 τ_p w, ¬ Read nt S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      EnvRead (Env.consAnon h' Ω₁) π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ (Env.consAnon h' Ω₁).InsideFoldedHidingChain π' α₀ →
      ((Env.consAnon h' Ω₁).OutsideCurFrame π' ∨ (Env.consAnon h' Ω₁).EntersPinnedContent π') →
      ∃ π, EnvRead E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ E.InsideFoldedHidingChain π α₀ ∧
        ((Env.consAnon h' Ω₁).OutsideCurFrame π' → E.OutsideCurFrame π) ∧
        ((Env.consAnon h' Ω₁).EntersPinnedContent π' → E.EntersPinnedContent π) := by
  obtain ⟨x, root, hb, hv⟩ := hvis
  cases hw with
  | @base root₀ root' hlook hwrite hΩ =>
      subst hΩ
      have hroot : root₀ = root := by
        have h₁ : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
        exact Option.some.inj (hlook.symm.trans h₁)
      subst hroot
      exact Env.e2Corr_writeHead_cE2 hΩb hcurE hb hicur hwrite hv hch hhead hnt

/-! ### The transfer -/

/-- **`dead_forms_outer` and `pinned_dead_forms` from a correspondence of their subjects.** Every
    target subject outside the current frame or entering a pinned content is the same subject at a
    source position, not inside a folded value hiding its chain there, entering a pinned content
    when the target one does, and outside the source's current frame when the target one is outside
    the target's — or, for the latter, has its form or a frozen escape in the target directly
    (`hcorr`). The forms move along `hle`, the frozen escapes along `hfz`, and the pinned class
    along `hcls`. -/
theorem Env.e2Outer_pinned_of_corr_cE2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {E E' : Env} (ho : Env.DeadFormsOuter D Δ Γ E) (hp : Env.PinnedDeadForms D Δ Γ E)
    (hle : BC.Ctx.Le (Env.hctx Γ E) (Env.hctx Γ' E'))
    (hfz : Γ.frozen ∪ Env.frz Γ E ⊆ Γ'.frozen ∪ Env.frz Γ' E')
    (hcls : ∀ α₀, α₀ ∈ E'.hidden.toFinset \ Env.prot Γ' E' →
      α₀ ∈ E.hidden.toFinset \ Env.prot Γ E)
    (hcorr : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      EnvRead E' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → ¬ E'.InsideFoldedHidingChain π' α₀ →
      (E'.OutsideCurFrame π' ∨ E'.EntersPinnedContent π') →
      ∃ π, EnvRead E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ E.InsideFoldedHidingChain π α₀ ∧
        (E'.OutsideCurFrame π' → E.OutsideCurFrame π ∨
          HasType D Δ (Env.hctx Γ' E') ∅ w τ_p ∨ α₀ ∈ Γ'.frozen ∪ Env.frz Γ' E') ∧
        (E'.EntersPinnedContent π' → E.EntersPinnedContent π)) :
    Env.DeadFormsOuter D Δ Γ' E' ∧ Env.PinnedDeadForms D Δ Γ' E' := by
  refine ⟨fun π' ℓ α₀ τ_p_0 τ_p w hr hex hout => ?_, fun π' ℓ α₀ τ_p_0 τ_p w hr hent hα hex => ?_⟩
  · obtain ⟨π, hr₀, hex₀, hout₀, -⟩ := hcorr π' ℓ α₀ τ_p_0 τ_p w hr hex (.inl hout)
    rcases hout₀ hout with h | h
    · exact (ho π ℓ α₀ τ_p_0 τ_p w hr₀ hex₀ h).imp (HasType.mono hle) (fun hz => hfz hz)
    · exact h
  · obtain ⟨π, hr₀, hex₀, -, hent₀⟩ := hcorr π' ℓ α₀ τ_p_0 τ_p w hr hex (.inr hent)
    exact HasType.mono hle (hp π ℓ α₀ τ_p_0 τ_p w hr₀ (hent₀ hent) (hcls α₀ hα) hex₀)

/-- `frz` only reads the frozen lifetimes and the anchor pairs, up to permutation. -/
theorem Env.frz_congr_perm_cE2 {Γ : LftCtx} {Ω Ω' : Env}
    (ha : ∀ p, p ∈ Ω.anchors ↔ p ∈ Ω'.anchors) : Env.frz Γ Ω = Env.frz Γ Ω' :=
  Finset.Subset.antisymm (Env.reach_mono_of_anchors subset_rfl fun p h => (ha p).mp h)
    (Env.reach_mono_of_anchors subset_rfl fun p h => (ha p).mpr h)

/-! ### Wrapping the top held value (Rv-New) -/

/-- **The subjects of `Env.consAnon u X`, `u` wrapping `v`**, are those of `Env.consAnon v X` at the
    same position: below the wrapper they are `v`'s, and the wrapper itself is no mutable
    borrow. -/
theorem Env.e2Corr_wrapHead_cE2 {X : Env} {u v : Value} {e₀ : PathElem}
    (hwr : Value.WrapOf u v e₀) (huMB : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hch : ∀ α₀, Env.chain (Env.consAnon u X) α₀ = Env.chain (Env.consAnon v X) α₀)
    {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hr : EnvRead (Env.consAnon u X) π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hex : ¬ (Env.consAnon u X).InsideFoldedHidingChain π' α₀) :
    ∃ π : Path, π.pos = π'.pos ∧ EnvRead (Env.consAnon v X) π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
      ¬ (Env.consAnon v X).InsideFoldedHidingChain π α₀ ∧
      ((Env.consAnon u X).EntersPinnedContent π' → (Env.consAnon v X).EntersPinnedContent π) := by
  obtain ⟨k, Q⟩ := π'
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  cases k with
  | zero =>
      rw [Env.bindings_consAnon, List.getElem?_cons_zero] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      rcases hwr.read_cases hrd with ⟨-, he⟩ | ⟨S, rfl, -⟩
      · exact absurd he.symm (huMB ℓ α₀ none τ_p_0 τ_p w)
      · obtain ⟨hc₁, hc₂, hc₃⟩ := Env.corr_cE2 (Ω := Env.consAnon v X) (Ω' := Env.consAnon u X)
          (π := ⟨0, S⟩) (π' := ⟨0, e₀ :: S⟩) (b := .anon) (b' := .anon) (A := []) (A' := [e₀])
          (S := S) (by simp) (by simp) rfl rfl (.base rfl rfl) hwr.read_child (Value.visibleAlong_nil _) hwr.visible hch
        exact ⟨⟨0, S⟩, rfl, (hc₁ _).mp hr, fun h => hex ((hc₂ α₀).mpr h), hc₃.mp⟩
  | succ j =>
      have hb : (Env.consAnon v X).bindings[j + 1]? = some (b₁, v₁) := by simpa using hb₁
      obtain ⟨hc₁, hc₂, hc₃⟩ := Env.corr_same_cE2 (π := ⟨j + 1, Q⟩) (π' := ⟨j + 1, Q⟩) hb hb₁ rfl
        hch
      exact ⟨⟨j + 1, Q⟩, rfl, (hc₁ _).mp hr, fun h => hex ((hc₂ α₀).mpr h), hc₃.mp⟩

/-- **Replacing the top held value keeps the kit** (`Rv-New`: `v ↦ box v`), given the conjuncts
    `Env.SimKitB` at the target, the hidden lifetimes and anchor pairs kept: the subjects of
    `outer_prot_forms` lie below the head (`Env.OuterProtForms.consAnon_swap`). -/
theorem Env.SimKitH.wrapHead_cE2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {u v : Value}
    (hk : Env.SimKitH D Δ Γ (v :: held) Ω)
    (hkB : Env.SimKitB D Δ Γ (Env.consAnonList (u :: held) Ω))
    (hH : ∀ a, a ∈ (Env.consAnonList (u :: held) Ω).hidden ↔
      a ∈ (Env.consAnonList (v :: held) Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList (u :: held) Ω).anchors ↔
      p ∈ (Env.consAnonList (v :: held) Ω).anchors) :
    Env.SimKitH D Δ Γ (u :: held) Ω :=
  ⟨hkB.pmbAnchorsHidden, hkB.phiFoldExists,
    Env.OuterProtForms.consAnon_swap (X := Env.consAnonList held Ω) hk.outerProtForms hH hA⟩

end BorrowCheck.LLBCA

end
