module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19Run388

/-!
# DF′: the landing covers of the CallPtr `End {γ}` along the End run (round m391A)

`reports/bc3-wA-m391.md` (Part B). DF′ (`ReorgEnd.G19Land_m388A`, `Call/Frame/G19Run388.lean`) asks,
at every state of a checked End run, that the receiving node of a landing step at a named
current-frame position of a root not endable at the phase start, not below an entry cover, has a
forgettable ancestor-or-self or a forgettability source above it. It is proved here from a **run
invariant** (`Env.LandInv_m391A`): every *potential landing site* (`Env.PotSite_m391A`: a loan or
reserved borrow with a dead hard lifetime, a reserved loan whose `β₀` is dead, a cyclic mutable loan
or cyclic reserved borrow whose partner is not above it) of a relevant root has such a cover, or is
entry-covered.

* `Env.LandInv_m391A.write`: one write that keeps the cover of every site not at or below it
  (a write at or below the site's cover node lowers the cover's BC view; one strictly above the
  site's source keeps the source's head, `Write.sameHead_m391A`), given a cover of the sites read
  in the written value;
* the written values of the rules: view resets (same children), a landing (the receiving node is a
  potential site, its cover carries to the landed content), the cyclic conversions (the content
  moves from `deref` / `loan` to `cycle` / `loan` below the new cyclic node), the activations;
* `DirectReorgEnd.landInv_m391A` (every rule), `ReorgEnd.Checked.landInv_m391A` (the run);
* `ReorgEnd.g19Land_of_landInv_m391A`: DF′ from the invariant at the phase start.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### Heads: symmetry, transitivity -/

theorem Value.SameHead_m391A.symm {x v : Value} (h : Value.SameHead_m391A x v) :
    Value.SameHead_m391A v x :=
  ⟨fun Ξ => (h.pot Ξ).symm, h.cml.symm, h.crb.symm, h.cmb.symm, h.crl.symm,
    fun e => (h.src e).symm⟩

theorem Value.SameHead_m391A.trans {x y v : Value} (h₁ : Value.SameHead_m391A x y)
    (h₂ : Value.SameHead_m391A y v) : Value.SameHead_m391A x v :=
  ⟨fun Ξ => (h₂.pot Ξ).trans (h₁.pot Ξ), h₂.cml.trans h₁.cml, h₂.crb.trans h₁.crb,
    h₂.cmb.trans h₁.cmb, h₂.crl.trans h₁.crl, fun e => (h₂.src e).trans (h₁.src e)⟩

/-! ### The invariant -/

/-- Proof-only (round m391A): **a partner above `π`**: a node of identifier `ℓ` (by `idf`) at a
    path `π_b` with `π_b ++ [e₀]` a prefix of `π` (a cyclic mutable borrow along `cycle`, a cyclic
    reserved loan along `loan`). -/
def Env.Above_m391A (idf : Value → Option LoanId) (e₀ : PathElem) (s : Env) (π : Path)
    (ℓ : LoanId) : Prop :=
  ∃ (π_b : Path) (b : Value), EnvRead s π_b b ∧ idf b = some ℓ ∧ (π_b ++ [e₀]).IsPrefix π

/-- Proof-only (round m391A): **a potential landing site** `v` at `π` of `s` in the phase context
    `Ξ`: its head is one (`Value.PotHead_m391A`), and a cyclic mutable loan (cyclic reserved
    borrow) has no cyclic mutable borrow (cyclic reserved loan) of its identifier above it. -/
def Env.PotSite_m391A (Ξ : BC.LftCtx) (s : Env) (π : Path) (v : Value) : Prop :=
  v.PotHead_m391A Ξ ∧
    (∀ ℓ, v.cmlId_m391A = some ℓ → ¬ Env.Above_m391A Value.cmbId_m391A .cycle s π ℓ) ∧
    (∀ ℓ, v.crbId_m391A = some ℓ → ¬ Env.Above_m391A Value.crlId_m391A .loan s π ℓ)

/-- Proof-only (round m391A): **a landing cover** of `π` in `s`: a forgettable ancestor-or-self,
    a forgettability source above, or an entry cover (`EC`, a predicate of the phase start). -/
def Env.LCov_m391A (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (EC : Path → Prop)
    (s : Env) (π : Path) : Prop :=
  Env.ForgCov_m388A D Δ Ξ s π ∨ Env.SrcAbove_m391A s π ∨ EC π

/-- Proof-only (round m391A): **the landing invariant** of a state `s` of the End run: every
    potential landing site at a position of a relevant root (`R`, a predicate of positions) has a
    landing cover. -/
def Env.LandInv_m391A (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (R : Nat → Prop)
    (EC : Path → Prop) (s : Env) : Prop :=
  ∀ (π : Path) (v : Value), R π.pos → EnvRead s π v → Env.PotSite_m391A Ξ s π v →
    Env.LCov_m391A D Δ Ξ EC s π

/-- A potential site with no cyclic identifier. -/
theorem Env.PotSite_m391A.of_noCyc {Ξ : BC.LftCtx} {s : Env} {π : Path} {v : Value} (hp : v.PotHead_m391A Ξ)
    (h₁ : v.cmlId_m391A = none) (h₂ : v.crbId_m391A = none) : Env.PotSite_m391A Ξ s π v :=
  ⟨hp, fun _ h => (by rw [h₁] at h; cases h), fun _ h => (by rw [h₂] at h; cases h)⟩

/-! ### Paths -/

/-- A path below another, as an append. -/
theorem Path.eq_append_of_isPrefix_m391A {π_w π : Path} (h : π_w.IsPrefix π) :
    ∃ S : PathElems, π = π_w ++ S := by
  obtain ⟨hp, S, hS⟩ := h
  obtain ⟨pos, P⟩ := π
  change π_w.pos = pos at hp
  change π_w.projs ++ S = P at hS
  subst hp hS
  exact ⟨S, rfl⟩

/-- Reads are deterministic. -/
theorem EnvRead.det_m391A {s : Env} {π : Path} {u v : Value} (h : EnvRead s π u)
    (h' : EnvRead s π v) : u = v := by
  obtain ⟨p, P⟩ := π
  exact EnvRead.det h h'

/-- The empty extension. -/
theorem Path.append_nil_m391A (π : Path) : π ++ ([] : PathElems) = π := by
  obtain ⟨p, P⟩ := π
  change (⟨p, P ++ []⟩ : Path) = ⟨p, P⟩
  rw [List.append_nil]

/-- A read below a node, through the node. -/
theorem EnvRead.below_m391A {s : Env} {π : Path} {n v : Value} {S : PathElems}
    (hn : EnvRead s π n) (hv : EnvRead s (π ++ S) v) : Read n S v := by
  obtain ⟨b, root, hget, hrd⟩ := EnvRead.iff_bindings.mp hn
  obtain ⟨b', root', hget', hrd'⟩ := EnvRead.iff_bindings.mp hv
  change s.bindings[π.pos]? = _ at hget'
  rw [hget] at hget'
  cases hget'
  obtain ⟨m, hm, hmS⟩ := Read.split hrd'
  obtain rfl := Read.det hm hrd
  exact hmS

/-- A read below a node, from a read in the node. -/
theorem EnvRead.extend_m391A {s : Env} {π : Path} {n v : Value} {S : PathElems}
    (hn : EnvRead s π n) (hv : Read n S v) : EnvRead s (π ++ S) v :=
  EnvRead.append (π₀ := π.projs) (pos := π.pos) hn hv

/-! ### Covers across a write -/

/-- **A forgettable ancestor-or-self is kept by a lowering write that is not strictly above the
    site** (the cover node is at or below the write: lowered; beside it: kept). -/
theorem Env.ForgCov_m388A.carry_m391A {Ξ : BC.LftCtx} {s₁ s₂ : Env} {π_w π : Path}
    {old new : Value} (h : Env.ForgCov_m388A D Δ Ξ s₁ π) (hr : EnvRead s₁ π_w old)
    (hw : EnvWrite s₁ π_w new s₂) (hvw : Env.VariantsWf D Δ s₁)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC)
    (hns : ¬ ∃ e T, π.pos = π_w.pos ∧ π.projs = π_w.projs ++ e :: T) :
    Env.ForgCov_m388A D Δ Ξ s₂ π := by
  obtain ⟨Q, R, c, Α, inside, hπ, hc, hf⟩ := h
  by_cases hQ : π_w.IsPrefix ⟨π.pos, Q⟩
  · obtain ⟨hp, X, hX⟩ := hQ
    change π_w.pos = π.pos at hp
    change π_w.projs ++ X = Q at hX
    cases X with
    | nil =>
        rw [List.append_nil] at hX
        subst hX
        have hπw : (⟨π.pos, π_w.projs⟩ : Path) = π_w := by
          obtain ⟨p, P⟩ := π_w
          change p = π.pos at hp
          subst hp
          rfl
        rw [hπw] at hc
        obtain rfl := EnvRead.det_m391A hc hr
        exact ⟨π_w.projs, R, new, Α, inside, hπ, hπw ▸ hw.read_written,
          BC.Forgettable.of_subtype (hlow Α) hf⟩
    | cons e X =>
        exact absurd ⟨e, X ++ R, hp.symm, by rw [hπ, ← hX]; simp⟩ hns
  · obtain ⟨v, hv, h | ⟨-, -, hlv⟩⟩ := hw.read_fwd_m391A hr hc hQ
    · subst h
      exact ⟨Q, R, v, Α, inside, hπ, hv, hf⟩
    · exact ⟨Q, R, v, Α, inside, hπ, hv,
        BC.Forgettable.of_subtype (hlv D Δ Ξ hlow (hvw _ _ hc) Α) hf⟩

/-- **A landing cover is kept by a lowering write that is not strictly above the site.** -/
theorem Env.LCov_m391A.carry {Ξ : BC.LftCtx} {EC : Path → Prop} {s₁ s₂ : Env}
    {π_w π : Path} {old new : Value} (h : Env.LCov_m391A D Δ Ξ EC s₁ π)
    (hr : EnvRead s₁ π_w old) (hw : EnvWrite s₁ π_w new s₂) (hvw : Env.VariantsWf D Δ s₁)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC)
    (hns : ¬ ∃ e T, π.pos = π_w.pos ∧ π.projs = π_w.projs ++ e :: T) :
    Env.LCov_m391A D Δ Ξ EC s₂ π := by
  rcases h with h | h | h
  · exact .inl (h.carry_m391A hr hw hvw hlow hns)
  · exact .inr (.inl (h.carry hw hr hns))
  · exact .inr (.inr h)

/-- A landing cover of a site is one of every site below it. -/
theorem Env.LCov_m391A.append {Ξ : BC.LftCtx} {EC : Path → Prop}
    (hEC : ∀ (π : Path) (S : PathElems), EC π → EC (π ++ S)) {s : Env} {π : Path} (h : Env.LCov_m391A D Δ Ξ EC s π)
    (S : PathElems) : Env.LCov_m391A D Δ Ξ EC s (π ++ S) := by
  rcases h with ⟨Q, R, c, Α, inside, hπ, hc, hf⟩ | h | h
  · exact .inl ⟨Q, R ++ S, c, Α, inside, by
      change π.projs ++ S = _
      rw [hπ]
      simp, hc, hf⟩
  · exact .inr (.inl (h.append S))
  · exact .inr (.inr (hEC π S h))

/-! ### Potential sites across a write -/

/-- A partner above a site, not at or below a write, is kept by it. -/
theorem Env.Above_m391A.fwd {idf : Value → Option LoanId} {e₀ : PathElem}
    (hid : ∀ x v, Value.SameHead_m391A x v → idf v = idf x) {s₁ s₂ : Env} {π_w π : Path}
    {old new : Value} {ℓ : LoanId} (h : Env.Above_m391A idf e₀ s₁ π ℓ)
    (hr : EnvRead s₁ π_w old) (hw : EnvWrite s₁ π_w new s₂) (hn : ¬ π_w.IsPrefix π) :
    Env.Above_m391A idf e₀ s₂ π ℓ := by
  obtain ⟨π_b, b, hb, hbid, hpre⟩ := h
  have hnb : ¬ π_w.IsPrefix π_b := by
    rintro ⟨hp, X, hX⟩
    obtain ⟨hp', Y, hY⟩ := hpre
    exact hn ⟨hp.trans hp', ⟨X ++ [e₀] ++ Y, by
      change π_b.projs ++ [e₀] ++ Y = π.projs at hY
      rw [← hY, ← hX]
      simp⟩⟩
  obtain ⟨b', hb', h | ⟨-, hsh, -⟩⟩ := hw.read_fwd_m391A hr hb hnb
  · subst h
    exact ⟨π_b, b', hb', hbid, hpre⟩
  · exact ⟨π_b, b', hb', by rw [hid _ _ hsh, hbid], hpre⟩

/-- **A potential site not at or below a write was one before it** (its head, and its partners
    are kept by the write). -/
theorem Env.PotSite_m391A.back {Ξ : BC.LftCtx} {s₁ s₂ : Env} {π_w π : Path} {old new v : Value}
    (hr : EnvRead s₁ π_w old) (hw : EnvWrite s₁ π_w new s₂) (hrd : EnvRead s₂ π v)
    (hn : ¬ π_w.IsPrefix π) (hp : Env.PotSite_m391A Ξ s₂ π v) :
    ∃ x, EnvRead s₁ π x ∧ Env.PotSite_m391A Ξ s₁ π x := by
  obtain ⟨x, hx, hxv⟩ := hw.read_back_m391A hrd hn
  have hsh : Value.SameHead_m391A x v := by
    rcases hxv with rfl | ⟨-, h⟩
    · exact .refl _
    · exact h
  refine ⟨x, hx, (hsh.pot Ξ).mp hp.1, fun ℓ hℓ ha => ?_, fun ℓ hℓ ha => ?_⟩
  · exact hp.2.1 ℓ (hsh.cml.trans hℓ) (ha.fwd (fun _ _ h => h.cmb) hr hw hn)
  · exact hp.2.2 ℓ (hsh.crb.trans hℓ) (ha.fwd (fun _ _ h => h.crl) hr hw hn)

/-- **The invariant across one write**, given a landing cover of the potential sites read in the
    written value (`hin`): a site not at or below the write was a site before it, with a cover the
    write keeps. -/
theorem Env.LandInv_m391A.write {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}
    {s₁ s₂ : Env} {π_w : Path} {old new : Value} (hJ : Env.LandInv_m391A D Δ Ξ R EC s₁)
    (hr : EnvRead s₁ π_w old) (hw : EnvWrite s₁ π_w new s₂) (hvw : Env.VariantsWf D Δ s₁)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC)
    (hin : ∀ (S : PathElems) (v : Value), R π_w.pos → Read new S v →
      Env.PotSite_m391A Ξ s₂ (π_w ++ S) v → Env.LCov_m391A D Δ Ξ EC s₂ (π_w ++ S)) :
    Env.LandInv_m391A D Δ Ξ R EC s₂ := by
  intro π v hR hrd hp
  by_cases hpre : π_w.IsPrefix π
  · obtain ⟨S, rfl⟩ := Path.eq_append_of_isPrefix_m391A hpre
    exact hin S v hR (hw.read_written.below_m391A hrd) hp
  · obtain ⟨x, hx, hpx⟩ := hp.back hr hw hrd hpre
    exact (hJ π x hR hx hpx).carry hr hw hvw hlow (Path.not_strict_of_not_prefix_m391A hpre)

/-! ### The written values -/

/-- **A written value with no potential head**: nothing to cover. -/
theorem Env.LandInv_m391A.hin_none {Ξ : BC.LftCtx} {EC : Path → Prop} {s₂ : Env} {π_w : Path}
    {new : Value} {R : Nat → Prop} (hno : ∀ S v, Read new S v → ¬ v.PotHead_m391A Ξ) :
    ∀ (S : PathElems) (v : Value), R π_w.pos → Read new S v →
      Env.PotSite_m391A Ξ s₂ (π_w ++ S) v → Env.LCov_m391A D Δ Ξ EC s₂ (π_w ++ S) :=
  fun S v _ hrd hp => absurd hp.1 (hno S v hrd)

/-- **A landing**: the written position has a landing cover after the write. -/
theorem Env.LandInv_m391A.hin_land {Ξ : BC.LftCtx} {EC : Path → Prop}
    (hEC : ∀ (π : Path) (S : PathElems), EC π → EC (π ++ S)) {s₂ : Env} {π_w : Path} {new : Value} {R : Nat → Prop}
    (hcov : R π_w.pos → Env.LCov_m391A D Δ Ξ EC s₂ π_w) :
    ∀ (S : PathElems) (v : Value), R π_w.pos → Read new S v →
      Env.PotSite_m391A Ξ s₂ (π_w ++ S) v → Env.LCov_m391A D Δ Ξ EC s₂ (π_w ++ S) :=
  fun S _ hR _ _ => (hcov hR).append hEC S

/-- A potential site of the old value at the written position, covered: its cover after the
    write (the write at the site lowers its own node). -/
theorem Env.LandInv_m391A.cov_at {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}
    {s₁ s₂ : Env} {π_w : Path} {old new : Value} (hJ : Env.LandInv_m391A D Δ Ξ R EC s₁)
    (hr : EnvRead s₁ π_w old) (hw : EnvWrite s₁ π_w new s₂) (hvw : Env.VariantsWf D Δ s₁)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hR : R π_w.pos)
    (hp : Env.PotSite_m391A Ξ s₁ π_w old) : Env.LCov_m391A D Δ Ξ EC s₂ π_w :=
  (hJ π_w old hR hr hp).carry hr hw hvw hlow (Path.not_strict_self_m391A _)

/-- A view reset: the same head and the same children. -/
structure Value.Reset_m391A (old new : Value) : Prop where
  head : Value.SameHead_m391A old new
  child : ∀ e, new.childAt e = old.childAt e

/-- A read strictly below a view reset. -/
theorem Value.Reset_m391A.read_cons {old new v : Value} (h : Value.Reset_m391A old new)
    {e : PathElem} {T : PathElems} : Read new (e :: T) v ↔ Read old (e :: T) v :=
  ⟨Read.of_sameChildren_m380A (fun e => (h.child e).symm),
    Read.of_sameChildren_m380A h.child⟩

/-- An environment read strictly below a view reset, carried across it. -/
theorem Value.Reset_m391A.envRead_cons {s₁ s₂ : Env} {π_w : Path} {old new v : Value}
    (h : Value.Reset_m391A old new) (hr : EnvRead s₁ π_w old) (hw : EnvWrite s₁ π_w new s₂)
    {e : PathElem} {T : PathElems} (hv : EnvRead s₁ (π_w ++ e :: T) v) :
    EnvRead s₂ (π_w ++ e :: T) v :=
  hw.read_written.extend_m391A (h.read_cons.mpr (hr.below_m391A hv))

/-- A read at or below a view reset's position after it, pulled back: the node itself, or one
    strictly below it that was there. -/
theorem Value.Reset_m391A.read_back_at {s₁ s₂ : Env} {π_w : Path} {old new v : Value}
    (h : Value.Reset_m391A old new) (hr : EnvRead s₁ π_w old) (hw : EnvWrite s₁ π_w new s₂)
    {X : PathElems} (hv : EnvRead s₂ (π_w ++ X) v) :
    ∃ x, EnvRead s₁ (π_w ++ X) x ∧ Value.SameHead_m391A x v := by
  cases X with
  | nil =>
      have hv' : Read new [] v := hw.read_written.below_m391A hv
      obtain rfl := Read.det hv' (.base rfl rfl)
      exact ⟨old, by rw [Path.append_nil_m391A]; exact hr, h.head⟩
  | cons e T =>
      exact ⟨v, hr.extend_m391A (h.read_cons.mp (hw.read_written.below_m391A hv)), .refl _⟩

/-- A read at or below a view reset's position before it, carried forward. -/
theorem Value.Reset_m391A.read_fwd_at {s₁ s₂ : Env} {π_w : Path} {old new x : Value}
    (h : Value.Reset_m391A old new) (hr : EnvRead s₁ π_w old) (hw : EnvWrite s₁ π_w new s₂)
    {X : PathElems} (hx : EnvRead s₁ (π_w ++ X) x) :
    ∃ v, EnvRead s₂ (π_w ++ X) v ∧ Value.SameHead_m391A x v ∧
      (X = [] → x = old ∧ v = new) ∧ (X ≠ [] → v = x) := by
  cases X with
  | nil =>
      have hx' : Read old [] x := hr.below_m391A hx
      obtain rfl := Read.det hx' (.base rfl rfl)
      exact ⟨new, by rw [Path.append_nil_m391A]; exact hw.read_written, h.head, fun _ => ⟨rfl, rfl⟩,
        fun h => absurd rfl h⟩
  | cons e T =>
      exact ⟨x, h.envRead_cons hr hw hx, .refl _, fun h => absurd h (List.cons_ne_nil _ _),
        fun _ => rfl⟩

/-- A partner node not at or below a write, carried forward. -/
theorem Env.Above_m391A.fwd_node {idf : Value → Option LoanId}
    (hid : ∀ x v, Value.SameHead_m391A x v → idf v = idf x) {s₁ s₂ : Env} {π_w π_b : Path}
    {old new b : Value} {ℓ : LoanId} (hb : EnvRead s₁ π_b b) (hbid : idf b = some ℓ)
    (hr : EnvRead s₁ π_w old) (hw : EnvWrite s₁ π_w new s₂) (hn : ¬ π_w.IsPrefix π_b) :
    ∃ b', EnvRead s₂ π_b b' ∧ idf b' = some ℓ := by
  obtain ⟨b', hb', h | ⟨-, hsh, -⟩⟩ := hw.read_fwd_m391A hr hb hn
  · subst h
    exact ⟨b', hb', hbid⟩
  · exact ⟨b', hb', by rw [hid _ _ hsh, hbid]⟩

/-- A partner above a site at or below a view reset, carried across it. -/
theorem Env.Above_m391A.fwd_reset {idf : Value → Option LoanId} {e₀ : PathElem}
    (hid : ∀ x v, Value.SameHead_m391A x v → idf v = idf x) {s₁ s₂ : Env} {π_w π : Path}
    {old new : Value} {ℓ : LoanId} (hrs : Value.Reset_m391A old new)
    (h : Env.Above_m391A idf e₀ s₁ π ℓ) (hr : EnvRead s₁ π_w old)
    (hw : EnvWrite s₁ π_w new s₂) : Env.Above_m391A idf e₀ s₂ π ℓ := by
  obtain ⟨π_b, b, hb, hbid, hpre⟩ := h
  by_cases hp : π_w.IsPrefix π_b
  · obtain ⟨X, rfl⟩ := Path.eq_append_of_isPrefix_m391A hp
    obtain ⟨b', hb', hsh, -, -⟩ := hrs.read_fwd_at hr hw hb
    exact ⟨π_w ++ X, b', hb', by rw [hid _ _ hsh, hbid], hpre⟩
  · obtain ⟨b', hb', hbid'⟩ := Env.Above_m391A.fwd_node hid hb hbid hr hw hp
    exact ⟨π_b, b', hb', hbid', hpre⟩

/-- **A view reset**: a site at or below the written position was one (of the old value) before,
    with a cover the reset keeps. -/
theorem Env.LandInv_m391A.hin_reset {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}
    {s₁ s₂ : Env} {π_w : Path} {old new : Value} (hJ : Env.LandInv_m391A D Δ Ξ R EC s₁)
    (hr : EnvRead s₁ π_w old) (hw : EnvWrite s₁ π_w new s₂) (hvw : Env.VariantsWf D Δ s₁)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hrs : Value.Reset_m391A old new) :
    ∀ (S : PathElems) (v : Value), R π_w.pos → Read new S v →
      Env.PotSite_m391A Ξ s₂ (π_w ++ S) v → Env.LCov_m391A D Δ Ξ EC s₂ (π_w ++ S) := by
  intro S v hR hrd hp
  obtain ⟨x, hx, hsh⟩ := hrs.read_back_at hr hw (hw.read_written.extend_m391A hrd)
  have hpx : Env.PotSite_m391A Ξ s₁ (π_w ++ S) x :=
    ⟨(hsh.pot Ξ).mp hp.1,
      fun ℓ hℓ ha => hp.2.1 ℓ (hsh.cml.trans hℓ) (ha.fwd_reset (fun _ _ h => h.cmb) hrs hr hw),
      fun ℓ hℓ ha => hp.2.2 ℓ (hsh.crb.trans hℓ) (ha.fwd_reset (fun _ _ h => h.crl) hrs hr hw)⟩
  rcases hJ (π_w ++ S) x hR hx hpx with ⟨Q, R', c, Α, inside, hπ, hc, hf⟩ | ⟨Q₁, e, R₁, y, c, hπ, hy, hyc⟩ |
      h
  · by_cases hQ : π_w.IsPrefix ⟨(π_w ++ S).pos, Q⟩
    · obtain ⟨X, hX⟩ := Path.eq_append_of_isPrefix_m391A hQ
      rw [hX] at hc
      obtain ⟨c', hc', -, h0, h1⟩ := hrs.read_fwd_at hr hw hc
      refine .inl ⟨Q, R', c', Α, inside, hπ, hX ▸ hc', ?_⟩
      by_cases hXn : X = []
      · obtain ⟨rfl, rfl⟩ := h0 hXn
        exact BC.Forgettable.of_subtype (hlow Α) hf
      · rw [h1 hXn]
        exact hf
    · obtain ⟨c', hc', h | ⟨-, -, hlv⟩⟩ := hw.read_fwd_m391A hr hc hQ
      · subst h
        exact .inl ⟨Q, R', c', Α, inside, hπ, hc', hf⟩
      · exact .inl ⟨Q, R', c', Α, inside, hπ, hc', BC.Forgettable.of_subtype (hlv D Δ Ξ hlow (hvw _ _ hc) Α) hf⟩
  · have hsrc : ∀ y', Value.SameHead_m391A y y' → ∃ c', y'.forgetSourceAt e = some c' :=
      fun y' h => Option.isSome_iff_exists.mp (by rw [h.src e, hyc]; rfl)
    by_cases hQ : π_w.IsPrefix ⟨(π_w ++ S).pos, Q₁⟩
    · obtain ⟨X, hX⟩ := Path.eq_append_of_isPrefix_m391A hQ
      rw [hX] at hy
      obtain ⟨y', hy', hsy, -, -⟩ := hrs.read_fwd_at hr hw hy
      obtain ⟨c', hc'⟩ := hsrc y' hsy
      exact .inr (.inl ⟨Q₁, e, R₁, y', c', hπ, hX ▸ hy', hc'⟩)
    · obtain ⟨y', hy', h | ⟨-, hsy, -⟩⟩ := hw.read_fwd_m391A hr hy hQ
      · subst h
        exact .inr (.inl ⟨Q₁, e, R₁, y', c, hπ, hy', hyc⟩)
      · obtain ⟨c', hc'⟩ := hsrc y' hsy
        exact .inr (.inl ⟨Q₁, e, R₁, y', c', hπ, hy', hc'⟩)
  · exact .inr (.inr h)

/-! ### Identifiers -/

theorem Value.mutBorrowId_of_cmb_m391A {v : Value} {ℓ : LoanId} (h : v.cmbId_m391A = some ℓ) :
    v.mutBorrowId = some ℓ := by
  cases v with
  | cyclicMutBorrow => exact h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | variants
  | bot | fnPtr | ifThenElse => exact nomatch h

theorem Value.loanId_of_crl_m391A {v : Value} {ℓ : LoanId} (h : v.crlId_m391A = some ℓ) :
    v.loanId = some ℓ := by
  cases v with
  | cyclicResLoan => exact h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | pinnedMutBorrow
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | box | adt | variants
  | bot | fnPtr | ifThenElse => exact nomatch h

/-- A node with no child and no potential head: nothing below it is a potential head. -/
theorem Value.noPot_of_leaf_m391A {Ξ : BC.LftCtx} {n : Value} (hch : ∀ e, n.childAt e = none)
    (hpn : ¬ n.PotHead_m391A Ξ) : ∀ S v, Read n S v → ¬ v.PotHead_m391A Ξ := by
  intro S v hr
  cases S with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hpn
  | cons e T =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      rw [hch e] at hc
      exact absurd hc (by simp)

/-- **The wrappers of an activated or cyclic reserved loan** (`activatedResLoan`, then a
    `fakeMutLoan` of no lifetime): a potential head read in the wrapped value lies in its core. -/
theorem Value.wrapRead_m391A {Ξ : BC.LftCtx} {b₁ b₂ : Bool} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {core v : Value} {S : PathElems}
    (hr : Read (if b₁ then Value.activatedResLoan α τ_p τ_c β τ_f
        (if b₂ then .fakeMutLoan none core else core)
      else (if b₂ then .fakeMutLoan none core else core)) S v) (hp : v.PotHead_m391A Ξ) :
    ∃ T, S = ((if b₁ then [PathElem.loan] else []) ++ (if b₂ then [PathElem.loan] else [])) ++ T ∧
      Read core T v := by
  have hfml : ∀ {S : PathElems}, Read (if b₂ then .fakeMutLoan none core else core) S v →
      ∃ T, S = (if b₂ then [PathElem.loan] else []) ++ T ∧ Read core T v := by
    intro S hr
    cases b₂ with
    | false => exact ⟨S, rfl, hr⟩
    | true =>
        simp only [↓reduceIte] at hr ⊢
        cases S with
        | nil =>
            obtain rfl := Read.det hr (.base rfl rfl)
            exact absurd hp (fun h => h)
        | cons e T =>
            obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hr
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                exact ⟨T, rfl, hcT⟩
            | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  cases b₁ with
  | false => simpa using hfml hr
  | true =>
      simp only [↓reduceIte] at hr ⊢
      cases S with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          exact absurd hp (fun h => h)
      | cons e T =>
          obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨T', hT', hr'⟩ := hfml hcT
              exact ⟨T', by simp [hT'], hr'⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- The core of the wrappers is read at the wrapper path. -/
theorem Value.wrapCore_m391A {b₁ b₂ : Bool} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {core : Value} :
    Read (if b₁ then Value.activatedResLoan α τ_p τ_c β τ_f
        (if b₂ then .fakeMutLoan none core else core)
      else (if b₂ then .fakeMutLoan none core else core))
      ((if b₁ then [PathElem.loan] else []) ++ (if b₂ then [PathElem.loan] else [])) core := by
  have hfml : Read (if b₂ then .fakeMutLoan none core else core)
      (if b₂ then [PathElem.loan] else []) core := by
    cases b₂ with
    | false => exact .base rfl rfl
    | true => exact Read.cons_iff.mpr ⟨core, rfl, .base rfl rfl⟩
  cases b₁ with
  | false => simpa using hfml
  | true => exact Read.cons_iff.mpr ⟨_, rfl, hfml⟩

/-! ### One step of the End run -/

section Step
variable {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}

/-- The structure of an entry cover at a state (`hECs` of the step lemmas): a cover node path
    above the cover at the state, every extension below the cover being covered. -/
def Env.ECAt_m391A (Ξ : BC.LftCtx) (EC : Path → Prop) (s : Env) : Prop :=
  ∀ π, EC π → ∃ Q P, π.projs = Q ++ P ∧ (∀ P', EC ⟨π.pos, Q ++ P'⟩) ∧
    ∀ Q₁ e Q₂, Q = Q₁ ++ e :: Q₂ → ∃ n, EnvRead s ⟨π.pos, Q₁⟩ n ∧ n.CoverNode_m380A Ξ

/-- A view reset across one write. -/
theorem Env.LandInv_m391A.reset {s t : Env} {π : Path} {old new : Value}
    (hJ : Env.LandInv_m391A D Δ Ξ R EC s) (hr : EnvRead s π old) (hw : EnvWrite s π new t) (hvw : Env.VariantsWf D Δ s)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hrs : Value.Reset_m391A old new) :
    Env.LandInv_m391A D Δ Ξ R EC t :=
  hJ.write hr hw hvw hlow (hJ.hin_reset hr hw hvw hlow hrs)

/-- A leaf write (no child, no potential head) across one write. -/
theorem Env.LandInv_m391A.leaf {s t : Env} {π : Path} {old new : Value}
    (hJ : Env.LandInv_m391A D Δ Ξ R EC s) (hr : EnvRead s π old) (hw : EnvWrite s π new t) (hvw : Env.VariantsWf D Δ s)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hch : ∀ e, new.childAt e = none)
    (hpn : ¬ new.PotHead_m391A Ξ) : Env.LandInv_m391A D Δ Ξ R EC t :=
  hJ.write hr hw hvw hlow (Env.LandInv_m391A.hin_none (Value.noPot_of_leaf_m391A hch hpn))

/-- A landing at a potential site across one write. -/
theorem Env.LandInv_m391A.land (hEC : ∀ (π : Path) (S : PathElems), EC π → EC (π ++ S))
    {s t : Env} {π : Path} {old new : Value}
    (hJ : Env.LandInv_m391A D Δ Ξ R EC s) (hr : EnvRead s π old) (hw : EnvWrite s π new t) (hvw : Env.VariantsWf D Δ s)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC)
    (hp : Env.PotSite_m391A Ξ s π old) : Env.LandInv_m391A D Δ Ξ R EC t :=
  hJ.write hr hw hvw hlow (Env.LandInv_m391A.hin_land hEC fun hR => hJ.cov_at hr hw hvw hlow hR hp)

/-- A cyclic mutable loan whose cyclic borrow is beside it, at a well-formed state: no cyclic
    mutable borrow of its identifier lies above it (the borrow is unique). -/
theorem Env.cmlNoAbove_m391A {s : Env} (hwf : Env.WellFormed D Δ Ξ s true) {π_b π_l : Path}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {v_c : Value} (hb : EnvRead s π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hdisj : Path.Disjoint π_b π_l) :
    ¬ Env.Above_m391A Value.cmbId_m391A .cycle s π_l ℓ := by
  rintro ⟨π_b', b', hb', hid, hpre⟩
  have he := hwf.borrowUnique hb hb' rfl (Value.mutBorrowId_of_cmb_m391A hid)
  rw [he] at hpre
  obtain ⟨hp, X, hX⟩ := hpre
  exact hdisj.1 ⟨hp, ⟨[PathElem.cycle] ++ X, by
    change π_b.projs ++ [PathElem.cycle] ++ X = π_l.projs at hX
    rw [← hX]
    simp⟩⟩

/-- A cyclic reserved borrow whose cyclic loan is beside it, at a well-formed state: no cyclic
    reserved loan of its identifier lies above it (the loan is unique). -/
theorem Env.crbNoAbove_m391A {s : Env} (hwf : Env.WellFormed D Δ Ξ s true) {π_l π_b : Path}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c : Value}
    (hl : EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c))
    (hdisj : Path.Disjoint π_l π_b) :
    ¬ Env.Above_m391A Value.crlId_m391A .loan s π_b ℓ := by
  rintro ⟨π_l', b', hb', hid, hpre⟩
  have he := hwf.loanUnique hl hb' rfl (Value.loanId_of_crl_m391A hid)
  rw [he] at hpre
  obtain ⟨hp, X, hX⟩ := hpre
  exact hdisj.1 ⟨hp, ⟨[PathElem.loan] ++ X, by
    change π_l.projs ++ [PathElem.loan] ++ X = π_b.projs at hX
    rw [← hX]
    simp⟩⟩

/-- A partner above a site at `s₁`, not at or below a write `s → s₁` beside the site, was there
    at `s`. -/
theorem Env.Above_m391A.back {idf : Value → Option LoanId} {e₀ : PathElem}
    (hid : ∀ x v, Value.SameHead_m391A x v → idf v = idf x) {s s₁ : Env} {π_w π : Path}
    {new : Value} {ℓ : LoanId} (h : Env.Above_m391A idf e₀ s₁ π ℓ)
    (hw : EnvWrite s π_w new s₁) (hn : ¬ π_w.IsPrefix π) : Env.Above_m391A idf e₀ s π ℓ := by
  obtain ⟨π_b, b, hb, hbid, hpre⟩ := h
  have hnb : ¬ π_w.IsPrefix π_b := by
    rintro ⟨hp, X, hX⟩
    obtain ⟨hp', Y, hY⟩ := hpre
    exact hn ⟨hp.trans hp', ⟨X ++ [e₀] ++ Y, by
      change π_b.projs ++ [e₀] ++ Y = π.projs at hY
      rw [← hY, ← hX]
      simp⟩⟩
  obtain ⟨x, hx, h | ⟨-, hsh⟩⟩ := hw.read_back_m391A hb hnb
  · subst h
    exact ⟨π_b, x, hx, hbid, hpre⟩
  · exact ⟨π_b, x, hx, by rw [← hid _ _ hsh, hbid], hpre⟩

end Step

/-! ### The cyclic-set enlargement -/

/-- Erasing the cyclic sets keeps the head. -/
theorem Value.sameHead_erase_m391A (v : Value) : Value.SameHead_m391A v v.eraseCyclicSets := by
  cases v with
  | resLoan =>
      simp only [Value.eraseCyclicSets]
      exact ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => Value.resLoan_src_m391A e⟩
  | bot o =>
      cases o with
      | none =>
          simp only [Value.eraseCyclicSets]
          exact ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      | some _ =>
          simp only [Value.eraseCyclicSets]
          exact ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none =>
          simp only [Value.eraseCyclicSets]
          exact ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      | some _ =>
          simp only [Value.eraseCyclicSets]
          exact ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none =>
          simp only [Value.eraseCyclicSets]
          exact ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      | some _ =>
          simp only [Value.eraseCyclicSets]
          exact ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse =>
      simp only [Value.eraseCyclicSets]
      exact ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩

/-- Values equal up to their cyclic sets have the same head. -/
theorem Value.sameHead_of_erase_m391A {x v : Value}
    (h : x.eraseCyclicSets = v.eraseCyclicSets) : Value.SameHead_m391A x v := by
  have h₁ := Value.sameHead_erase_m391A x
  have h₂ := (Value.sameHead_erase_m391A v).symm
  rw [h] at h₁
  exact h₁.trans h₂

/-- **The landing invariant across a cyclic-set enlargement** (reads correspond up to the cyclic
    sets, which neither the heads nor the BC views see). -/
theorem Env.LandInv_m391A.cyclicSetsEq {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}
    {s t : Env} (hJ : Env.LandInv_m391A D Δ Ξ R EC s) (heq : Env.CyclicSetsEq s t) :
    Env.LandInv_m391A D Δ Ξ R EC t := by
  have hab : ∀ {idf : Value → Option LoanId} {e₀ : PathElem} {π : Path} {ℓ : LoanId},
      (∀ x v, Value.SameHead_m391A x v → idf v = idf x) →
      Env.Above_m391A idf e₀ s π ℓ → Env.Above_m391A idf e₀ t π ℓ := by
    intro idf e₀ π ℓ hid ⟨π_b, b, hb, hbid, hpre⟩
    obtain ⟨b', hb', he⟩ := hb.cyclicSetsEq heq
    exact ⟨π_b, b', hb', by rw [hid _ _ (Value.sameHead_of_erase_m391A he), hbid], hpre⟩
  intro π v hR hrd hp
  obtain ⟨x, hx, he⟩ := hrd.cyclicSetsEq heq.symm
  have hsh : Value.SameHead_m391A x v := (Value.sameHead_of_erase_m391A he).symm
  have hpx : Env.PotSite_m391A Ξ s π x :=
    ⟨(hsh.pot Ξ).mp hp.1, fun ℓ hℓ ha => hp.2.1 ℓ (hsh.cml.trans hℓ) (hab (fun _ _ h => h.cmb) ha),
      fun ℓ hℓ ha => hp.2.2 ℓ (hsh.crb.trans hℓ) (hab (fun _ _ h => h.crl) ha)⟩
  rcases hJ π x hR hx hpx with ⟨Q, R', c, Α, inside, hπ, hc, hf⟩ | ⟨Q₁, e, R₁, y, c, hπ, hy, hyc⟩ |
      h
  · obtain ⟨c', hc', hce⟩ := hc.cyclicSetsEq heq
    refine .inl ⟨Q, R', c', Α, inside, hπ, hc', ?_⟩
    rwa [← Value.toBC_eraseCyclicSets c', ← hce, Value.toBC_eraseCyclicSets]
  · obtain ⟨y', hy', hye⟩ := hy.cyclicSetsEq heq
    have hs := (Value.sameHead_of_erase_m391A hye).src e
    rw [hyc] at hs
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hs
    exact .inr (.inl ⟨Q₁, e, R₁, y', c', hπ, hy', hc'⟩)
  · exact .inr (.inr h)

/-! ### The cyclic conversions -/

/-- A prefix of `B ++ d :: X`: at or above `B`, or below `B ++ [d]`. -/
theorem List.prefix_cases_m391A {α : Type} {B X Q R : List α} {d : α}
    (h : B ++ d :: X = Q ++ R) :
    (∃ Z, B = Q ++ Z ∧ R = Z ++ d :: X) ∨ (∃ Y, Q = B ++ d :: Y ∧ X = Y ++ R) := by
  rcases List.append_eq_append_iff.mp h with ⟨as, hQ, hX⟩ | ⟨bs, hB, hR⟩
  · cases as with
    | nil =>
        rw [List.append_nil] at hQ
        rw [List.nil_append] at hX
        exact .inl ⟨[], by rw [hQ, List.append_nil], by rw [← hX, List.nil_append]⟩
    | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at hX
        obtain ⟨rfl, hX⟩ := hX
        exact .inr ⟨as, hQ, hX⟩
  · exact .inl ⟨bs, hB, hR⟩

section Conv
variable {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}

/-- **A conversion that moves the content of a node** (the cyclic conversions): the node `ob` at
    `π_w`, whose content `v_c` hangs at `e_o`, is replaced by `new`, whose potential heads all lie
    in the content `v'_c` of its core (at `W ++ [e_n]`), `v'_c` being `v_c` with the node at `P_l`
    replaced by `nl` (whose reads are no potential sites: their partner is the core). A site of the
    content moves from `π_w ++ e_o :: X` to `π_w ++ W ++ e_n :: X` with its cover: a cover node at or
    above `π_w` is lowered, one in the content is lowered in `v'_c`; a source at `π_w` becomes the
    core's; an entry cover is above `π_w` (`ob` is no cover node). -/
theorem Env.LandInv_m391A.conv
    {s t : Env} {π_w : Path} {ob new core v_c v'_c ol nl : Value}
    {W P_l : PathElems} {e_o e_n : PathElem}
    (hJ : Env.LandInv_m391A D Δ Ξ R EC s) (hECs : Env.ECAt_m391A Ξ EC s)
    (hr : EnvRead s π_w ob) (hw : EnvWrite s π_w new t) (hvw : Env.VariantsWf D Δ s)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC ob.toBC)
    (hoc : ob.childAt e_o = some v_c) (hnc : ¬ ob.CoverNode_m380A Ξ)
    (hocmb : ob.cmbId_m391A = none) (hocrl : ob.crlId_m391A = none)
    (hosrc : (ob.forgetSourceAt e_o).isSome → (core.forgetSourceAt e_n).isSome)
    (hcore : Read new W core) (hcc : core.childAt e_n = some v'_c)
    (hshape : ∀ S v, Read new S v → v.PotHead_m391A Ξ →
      ∃ X, S = W ++ e_n :: X ∧ Read v'_c X v)
    (hrl : Read v_c P_l ol) (hwi : Write v_c P_l nl v'_c)
    (hlowl : ∀ Α, BC.Subtype D Δ.toBC Ξ Α nl.toBC ol.toBC)
    (hnl : ∀ Y v, Read nl Y v → ¬ Env.PotSite_m391A Ξ t (π_w ++ (W ++ e_n :: (P_l ++ Y))) v) :
    Env.LandInv_m391A D Δ Ξ R EC t := by
  have hcore_t : EnvRead t ⟨π_w.pos, π_w.projs ++ W⟩ core := hw.read_written.extend_m391A hcore
  have hin_t : ∀ {Y : PathElems} {y : Value}, Read v'_c Y y →
      EnvRead t (π_w ++ (W ++ e_n :: Y)) y := fun hy => by
    have h := hw.read_written.extend_m391A
      (hcore.append (Read.cons_iff.mpr ⟨v'_c, hcc, hy⟩))
    exact h
  have hin_s : ∀ {Y : PathElems} {y : Value}, EnvRead s ⟨π_w.pos, π_w.projs ++ e_o :: Y⟩ y →
      Read v_c Y y := fun {Y} {_} hy => by
    have h := hr.below_m391A (S := e_o :: Y) hy
    obtain ⟨c, hc, hcY⟩ := Read.cons_iff.mp h
    rw [hoc] at hc
    cases hc
    exact hcY
  have hfwd : ∀ {Y : PathElems} {y : Value}, Read v_c Y y → ¬ P_l <+: Y →
      ∃ y', Read v'_c Y y' ∧ Value.SameHead_m391A y y' ∧
        ∀ Α, BC.Subtype D Δ.toBC Ξ Α y'.toBC y.toBC := fun hy hn => by
    obtain ⟨y', hy', h | ⟨-, hsh, hlv⟩⟩ := Write.read_fwd_m391A hwi hrl hy hn
    · subst h
      exact ⟨y', hy', .refl _, fun _ => .reflOld rfl⟩
    · exact ⟨y', hy', hsh, hlv D Δ Ξ hlowl
        (((hvw _ _ hr).child hoc).read hy)⟩
  refine hJ.write hr hw hvw hlow ?_
  intro S v hR hrd hp
  obtain ⟨X, rfl, hX⟩ := hshape S v hrd hp.1
  by_cases hPX : P_l <+: X
  · obtain ⟨Y, rfl⟩ := hPX
    obtain ⟨m, hm, hmY⟩ := Read.split hX
    obtain rfl := Read.det hm hwi.readback
    exact absurd hp (hnl Y v hmY)
  obtain ⟨x, hx, hxv⟩ := Write.read_back_m391A hwi hX hPX
  have hsh : Value.SameHead_m391A x v := by
    rcases hxv with rfl | ⟨-, h⟩
    · exact .refl _
    · exact h
  have hxs : EnvRead s (π_w ++ (e_o :: X)) x := hr.extend_m391A (Read.cons_iff.mpr ⟨v_c, hoc, hx⟩)
  /- partners above the old site are partners above the new one -/
  have hab : ∀ {idf : Value → Option LoanId} {e₀ : PathElem} {ℓ : LoanId},
      (∀ x v, Value.SameHead_m391A x v → idf v = idf x) → idf ob = none →
      Env.Above_m391A idf e₀ s (π_w ++ (e_o :: X)) ℓ →
      Env.Above_m391A idf e₀ t (π_w ++ (W ++ e_n :: X)) ℓ := by
    intro idf e₀ ℓ hid hob ⟨π_b, b, hb, hbid, hpre⟩
    obtain ⟨hpp, R₀, hR₀⟩ := hpre
    change π_b.pos = π_w.pos at hpp
    change π_b.projs ++ [e₀] ++ R₀ = π_w.projs ++ e_o :: X at hR₀
    rw [List.append_assoc, List.singleton_append] at hR₀
    rcases List.prefix_cases_m391A hR₀.symm with ⟨Z, hZ, hZR⟩ | ⟨Y, hY, hXY⟩
    · cases Z with
      | nil =>
          rw [List.append_nil] at hZ
          have hpe : π_b = π_w := by
            obtain ⟨p, P⟩ := π_b
            obtain ⟨p', P'⟩ := π_w
            change p = p' at hpp
            change P' = P at hZ
            subst hpp hZ
            rfl
          subst hpe
          obtain rfl := EnvRead.det_m391A hb hr
          rw [hob] at hbid
          cases hbid
      | cons e Z =>
          simp only [List.cons_append, List.cons.injEq] at hZR
          obtain ⟨he, -⟩ := hZR
          subst he
          have hnb : ¬ π_w.IsPrefix π_b := by
            rintro ⟨-, T, hT⟩
            have := congrArg List.length hT
            have := congrArg List.length hZ
            simp at *
            omega
          obtain ⟨b', hb', hbid'⟩ := Env.Above_m391A.fwd_node hid hb hbid hr hw hnb
          refine ⟨π_b, b', hb', hbid', hpp, ⟨Z ++ W ++ e_n :: X, ?_⟩⟩
          change π_b.projs ++ [e₀] ++ (Z ++ W ++ e_n :: X) = π_w.projs ++ (W ++ e_n :: X)
          rw [hZ]
          simp
    · have hb' : EnvRead s ⟨π_w.pos, π_w.projs ++ e_o :: Y⟩ b := by
        have hpe : π_b = ⟨π_w.pos, π_w.projs ++ e_o :: Y⟩ := by
          obtain ⟨p, P⟩ := π_b
          change p = π_w.pos at hpp
          change P = _ at hY
          subst hpp hY
          rfl
        rw [← hpe]
        exact hb
      have hnY : ¬ P_l <+: Y := fun h => hPX (h.trans ⟨e₀ :: R₀, hXY.symm⟩)
      obtain ⟨b'', hb'', hsh', -⟩ := hfwd (hin_s hb') hnY
      refine ⟨π_w ++ (W ++ e_n :: Y), b'', hin_t hb'', by rw [hid _ _ hsh', hbid], rfl, ⟨R₀, ?_⟩⟩
      change π_w.projs ++ (W ++ e_n :: Y) ++ [e₀] ++ R₀ = π_w.projs ++ (W ++ e_n :: X)
      rw [hXY]
      simp
  have hpx : Env.PotSite_m391A Ξ s (π_w ++ (e_o :: X)) x :=
    ⟨(hsh.pot Ξ).mp hp.1,
      fun ℓ hℓ ha => hp.2.1 ℓ (hsh.cml.trans hℓ) (hab (fun _ _ h => h.cmb) hocmb ha),
      fun ℓ hℓ ha => hp.2.2 ℓ (hsh.crb.trans hℓ) (hab (fun _ _ h => h.crl) hocrl ha)⟩
  rcases hJ (π_w ++ (e_o :: X)) x hR hxs hpx with ⟨Q, R', c, Α, inside, hπ, hc, hf⟩ | ⟨Q₁, e₁, R₁, y, c, hπ, hy, hyc⟩ |
      h
  · change π_w.projs ++ e_o :: X = Q ++ R' at hπ
    rcases List.prefix_cases_m391A hπ with ⟨Z, hZ, -⟩ | ⟨Y, hY, hXY⟩
    · by_cases hZn : Z = []
      · subst hZn
        rw [List.append_nil] at hZ
        have hQ : (⟨π_w.pos, Q⟩ : Path) = π_w := by
          obtain ⟨p, P⟩ := π_w
          change P = Q at hZ
          subst hZ
          rfl
        change EnvRead s ⟨π_w.pos, Q⟩ c at hc
        rw [hQ] at hc
        obtain rfl := EnvRead.det_m391A hc hr
        refine .inl ⟨Q, W ++ e_n :: X, new, Α, inside, ?_, hQ ▸ hw.read_written,
          BC.Forgettable.of_subtype (hlow Α) hf⟩
        change π_w.projs ++ (W ++ e_n :: X) = Q ++ (W ++ e_n :: X)
        rw [hZ]
      · have hnb : ¬ π_w.IsPrefix ⟨π_w.pos, Q⟩ := by
          rintro ⟨-, T, hT⟩
          change π_w.projs ++ T = Q at hT
          have h1 := congrArg List.length hT
          have h2 := congrArg List.length hZ
          have h3 : Z.length ≠ 0 := fun h => hZn (List.length_eq_zero_iff.mp h)
          simp at h1 h2
          omega
        obtain ⟨c', hc', h | ⟨-, -, hlv⟩⟩ := hw.read_fwd_m391A hr hc hnb
        · subst h
          refine .inl ⟨Q, Z ++ W ++ e_n :: X, c', Α, inside, ?_, hc', hf⟩
          change π_w.projs ++ (W ++ e_n :: X) = Q ++ (Z ++ W ++ e_n :: X)
          rw [hZ]
          simp
        · refine .inl ⟨Q, Z ++ W ++ e_n :: X, c', Α, inside, ?_, hc',
            BC.Forgettable.of_subtype (hlv D Δ Ξ hlow (hvw _ _ hc) Α) hf⟩
          change π_w.projs ++ (W ++ e_n :: X) = Q ++ (Z ++ W ++ e_n :: X)
          rw [hZ]
          simp
    · subst hY
      have hnY : ¬ P_l <+: Y := fun h => hPX (h.trans ⟨R', hXY.symm⟩)
      obtain ⟨c', hc', -, hlc⟩ := hfwd (hin_s hc) hnY
      refine .inl ⟨π_w.projs ++ (W ++ e_n :: Y), R', c', Α, inside, ?_, hin_t hc',
        BC.Forgettable.of_subtype (hlc Α) hf⟩
      change π_w.projs ++ (W ++ e_n :: X) = π_w.projs ++ (W ++ e_n :: Y) ++ R'
      rw [hXY]
      simp
  · change π_w.projs ++ e_o :: X = Q₁ ++ e₁ :: R₁ at hπ
    rcases List.prefix_cases_m391A hπ with ⟨Z, hZ, hZR⟩ | ⟨Y, hY, hXY⟩
    · cases Z with
      | nil =>
          rw [List.append_nil] at hZ
          simp only [List.nil_append, List.cons.injEq] at hZR
          obtain ⟨rfl, rfl⟩ := hZR
          have hQ : (⟨π_w.pos, Q₁⟩ : Path) = π_w := by
            obtain ⟨p, P⟩ := π_w
            change P = Q₁ at hZ
            subst hZ
            rfl
          change EnvRead s ⟨π_w.pos, Q₁⟩ y at hy
          rw [hQ] at hy
          obtain rfl := EnvRead.det_m391A hy hr
          obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (hosrc (by rw [hyc]; rfl))
          refine .inr (.inl ⟨π_w.projs ++ W, e_n, R₁, core, c', ?_, hcore_t, hc'⟩)
          change π_w.projs ++ (W ++ e_n :: R₁) = π_w.projs ++ W ++ e_n :: R₁
          simp
      | cons e Z =>
          simp only [List.cons_append, List.cons.injEq] at hZR
          obtain ⟨he, -⟩ := hZR
          subst he
          have hnb : ¬ π_w.IsPrefix ⟨π_w.pos, Q₁⟩ := by
            rintro ⟨-, T, hT⟩
            change π_w.projs ++ T = Q₁ at hT
            have h1 := congrArg List.length hT
            have h2 := congrArg List.length hZ
            simp at h1 h2
            omega
          obtain ⟨y', hy', h | ⟨-, hsy, -⟩⟩ := hw.read_fwd_m391A hr hy hnb
          · subst h
            refine .inr (.inl ⟨Q₁, e₁, Z ++ W ++ e_n :: X, y', c, ?_, hy', hyc⟩)
            change π_w.projs ++ (W ++ e_n :: X) = Q₁ ++ e₁ :: (Z ++ W ++ e_n :: X)
            rw [hZ]
            simp
          · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (by rw [hsy.src e₁, hyc]; rfl)
            refine .inr (.inl ⟨Q₁, e₁, Z ++ W ++ e_n :: X, y', c', ?_, hy', hc'⟩)
            change π_w.projs ++ (W ++ e_n :: X) = Q₁ ++ e₁ :: (Z ++ W ++ e_n :: X)
            rw [hZ]
            simp
    · subst hY
      have hnY : ¬ P_l <+: Y := fun h => hPX (h.trans ⟨e₁ :: R₁, hXY.symm⟩)
      obtain ⟨y', hy', hsy, -⟩ := hfwd (hin_s hy) hnY
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (by rw [hsy.src e₁, hyc]; rfl)
      refine .inr (.inl ⟨π_w.projs ++ (W ++ e_n :: Y), e₁, R₁, y', c', ?_, hin_t hy', hc'⟩)
      change π_w.projs ++ (W ++ e_n :: X) = π_w.projs ++ (W ++ e_n :: Y) ++ e₁ :: R₁
      rw [hXY]
      simp
  · obtain ⟨Q, P, hQP, hcl, hnodes⟩ := hECs _ h
    change π_w.projs ++ e_o :: X = Q ++ P at hQP
    rcases List.prefix_cases_m391A hQP with ⟨Z, hZ, -⟩ | ⟨Y, hY, -⟩
    · refine .inr (.inr ?_)
      have h' : EC ⟨π_w.pos, Q ++ (Z ++ W ++ e_n :: X)⟩ := hcl (Z ++ W ++ e_n :: X)
      have he : (⟨π_w.pos, Q ++ (Z ++ W ++ e_n :: X)⟩ : Path) = π_w ++ (W ++ e_n :: X) := by
        obtain ⟨p, P'⟩ := π_w
        change P' = Q ++ Z at hZ
        change (⟨p, Q ++ (Z ++ W ++ e_n :: X)⟩ : Path) = ⟨p, P' ++ (W ++ e_n :: X)⟩
        rw [hZ]
        simp
      rw [he] at h'
      exact h'
    · obtain ⟨n, hn, hcn⟩ := hnodes π_w.projs e_o Y hY
      have hn' : EnvRead s π_w n := hn
      obtain rfl := EnvRead.det_m391A hn' hr
      exact absurd hcn hnc

end Conv

/-- The reads of a cyclic mutable borrow with a potential head lie in its content. -/
theorem Value.cmbShape_m391A {Ξ : BC.LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v'_c : Value} :
    ∀ S v, Read (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v'_c) S v → v.PotHead_m391A Ξ →
      ∃ X, S = [] ++ PathElem.cycle :: X ∧ Read v'_c X v := by
  intro S v hr hp
  cases S with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact absurd hp (fun h => h)
  | cons e X =>
      obtain ⟨c, hc, hcX⟩ := Read.cons_iff.mp hr
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨X, rfl, hcX⟩
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- A cyclic mutable loan of a converted borrow is no potential site: its borrow is above it. -/
theorem Env.cmlBelow_noPot_m391A {Ξ : BC.LftCtx} {t : Env} {π_b : Path} {ℓ : LoanId}
    {Α_c Α_c' : BC.LftSet} {β α : Option Lifetime} {vis : Bool} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v'_c : Value} {P : PathElems}
    (hb : EnvRead t π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v'_c)) :
    ∀ Y v, Read (Value.cyclicMutLoan vis ℓ Α_c' α τ_f τs) Y v →
      ¬ Env.PotSite_m391A Ξ t (π_b ++ ([] ++ PathElem.cycle :: (P ++ Y))) v := by
  intro Y v hr hp
  cases Y with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hp.2.1 ℓ rfl ⟨π_b, _, hb, rfl, rfl, ⟨P ++ [], by
        change π_b.projs ++ [PathElem.cycle] ++ (P ++ []) = π_b.projs ++ ([] ++ PathElem.cycle :: (P ++ []))
        simp⟩⟩
  | cons e T =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **The cyclic conversion of a mutable borrow** (ReorgEnd-MutableBorrow-Cyclic). -/
theorem Env.LandInv_m391A.mutBorrowCyclic {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}
    {s t : Env}
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞs : Env.hctx Ξ s = Ξ)
    (hECs : Env.ECAt_m391A Ξ EC s) (hJ : Env.LandInv_m391A D Δ Ξ R EC s)
    {π_b : Path} {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v'_c : Value}
    (hb : EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hl : EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs))
    (hα₀ : BC.LftDead Ξ (some α₀)) (hsplit : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨
      (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hwi : Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite s π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) t) :
    Env.LandInv_m391A D Δ Ξ R EC t := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
  have hrl : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := by
    obtain ⟨c, hc, hcl⟩ := Read.cons_iff.mp (hb.below_m391A hl)
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    exact hcl
  have hlowl := Value.mutLoanCyclicLow_m391A (D := D) (Δ := Δ) (Ξ := Ξ) (α₀ := α₀)
    (Α_c := Α_c) (vis := vis_l) (ℓ := ℓ) (τ_f := τ_f) (τs := τs) (hsplit.imp (·.2) (·.2))
  have hle := hwi.subtype_back_le hrl hlowl ((hwf.variantsWf _ _ hb).child (e := .deref) rfl)
  refine hJ.conv (e_o := .deref) (e_n := .cycle) hECs hb hw hwf.variantsWf (fun _ => ?_) rfl
    (fun h => hα₀.not_live h) rfl rfl
    (fun h => by simp [Value.forgetSourceAt] at h) (.base rfl rfl) rfl Value.cmbShape_m391A hrl hwi
    hlowl (Env.cmlBelow_noPot_m391A hw.read_written)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (hle _)

/-- **The cyclic conversion of a pinned mutable borrow** (ReorgEnd-PinnedMutableBorrow-Cyclic). -/
theorem Env.LandInv_m391A.pinnedMutBorrowCyclic {Ξ : BC.LftCtx} {R : Nat → Prop}
    {EC : Path → Prop} {s t : Env}
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞs : Env.hctx Ξ s = Ξ)
    (hECs : Env.ECAt_m391A Ξ EC s) (hJ : Env.LandInv_m391A D Δ Ξ R EC s)
    {π_b : Path} {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_l : Lifetime} {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v'_c : Value}
    (hb : EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hl : EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs))
    (hsplit : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hwi : Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite s π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) t) :
    Env.LandInv_m391A D Δ Ξ R EC t := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
  have hrl : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := by
    obtain ⟨c, hc, hcl⟩ := Read.cons_iff.mp (hb.below_m391A hl)
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    exact hcl
  have hlowl := Value.mutLoanCyclicLow_m391A (D := D) (Δ := Δ) (Ξ := Ξ) (α₀ := α₀)
    (Α_c := Α_c) (vis := vis_l) (ℓ := ℓ) (τ_f := τ_f) (τs := τs) (hsplit.imp (·.2) (·.2))
  refine hJ.conv (e_o := .deref) (e_n := .cycle) hECs hb hw hwf.variantsWf (fun _ => ?_) rfl (fun h => h)
    rfl rfl
    (fun h => by simp [Value.forgetSourceAt] at h) (.base rfl rfl) rfl Value.cmbShape_m391A hrl hwi
    hlowl (Env.cmlBelow_noPot_m391A hw.read_written)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)

/-- The reads of an optionally activated cyclic reserved borrow with a potential head: the cyclic
    reserved borrow itself. -/
theorem Value.crbWrapRead_m391A {Ξ : BC.LftCtx} {b : Bool} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β_b : Option Lifetime}
    {τ_b_0 τ_b τ_p' : BC.Ty} {τs : List BC.Ty} {Y : PathElems} {v : Value}
    (hr : Read (if b then Value.activatedResBorrow α τ_p β τ_f
        (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p' τs)
      else .cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p' τs) Y v) (hp : v.PotHead_m391A Ξ) :
    Y = (if b then [PathElem.loan] else []) ∧ v = .cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p' τs := by
  have hleaf : ∀ {Y : PathElems}, Read (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p' τs) Y v →
      Y = [] ∧ v = .cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p' τs := by
    intro Y hr
    cases Y with
    | nil => exact ⟨rfl, (Read.det hr (.base rfl rfl))⟩
    | cons e T =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  cases b with
  | false => simpa using hleaf hr
  | true =>
      simp only [↓reduceIte] at hr ⊢
      cases Y with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          exact absurd hp (fun h => h)
      | cons e T =>
          obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨rfl, rfl⟩ := hleaf hcT
              exact ⟨rfl, rfl⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **The cyclic conversion of a reserved borrow inside its loan** (ReorgEnd-ReservedBorrow-Cyclic). -/
theorem Env.LandInv_m391A.resBorrowCyclic {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}
    (hEC : ∀ (π : Path) (S : PathElems), EC π → EC (π ++ S)) {s t : Env}
    (hECs : Env.ECAt_m391A Ξ EC s) (hJ : Env.LandInv_m391A D Δ Ξ R EC s)
    (hvw : Env.VariantsWf D Δ s)
    {π_l : Path} {Pi_b : PathElems} {res_l res_b vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty} {v_c v'_c : Value}
    (hl : EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
    (hrb : Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hwi : Write v_c Pi_b (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) v'_c)
    (hw : EnvWrite s π_l (if res_l then
        Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)) t) :
    Env.LandInv_m391A D Δ Ξ R EC t := by
  have hlowl : ∀ Α, BC.Subtype D Δ.toBC Ξ Α (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).toBC
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC :=
    fun _ => .reflOld Value.resCycBorrowEq_m391A
  have hlow := Value.resCycLoanLow_m391A (res_l := res_l) (vis := vis) (ℓ := ℓ) (Α_c := Α_c)
    (α₀ := α₀) (β₀ := β₀) (α_l := α_l) (β_l := β_l) (τ_p_l := τ_p_l) (τ_f_l := τ_f_l)
    (τ_s_l := τ_s_l) (hwi.subtype_back_le hrb hlowl ((hvw _ _ hl).child (e := .loan) rfl))
  by_cases hβd : BC.LftDead Ξ (some β₀)
  · exact hJ.land hEC hl hw hvw hlow (.of_noCyc hβd rfl rfl)
  · have hcore_t := hw.read_written.extend_m391A (Value.wrapCore_m391A (b₁ := res_l)
      (b₂ := vis && β_l.isNone) (α := α_l) (β := β_l) (τ_p := τ_p_l) (τ_c := v'_c.toBC)
      (τ_f := latestFuture τ_f_l τ_s_l)
      (core := .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c))
    refine hJ.conv (e_o := .loan) (e_n := .loan) hECs hl hw hvw hlow rfl
      (fun h => hα₀.not_live h) rfl rfl
      (fun _ => rfl) Value.wrapCore_m391A rfl ?_ hrb hwi hlowl ?_
    · intro S v hr hp
      obtain ⟨T, rfl, hT⟩ := Value.wrapRead_m391A hr hp
      cases T with
      | nil =>
          obtain rfl := Read.det hT (.base rfl rfl)
          exact absurd hp hβd
      | cons e X =>
          obtain ⟨c, hc, hcX⟩ := Read.cons_iff.mp hT
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ⟨X, rfl, hcX⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
    · intro Y v hr hp
      obtain ⟨rfl, rfl⟩ := Value.crbWrapRead_m391A hr hp.1
      refine hp.2.2 ℓ rfl ⟨⟨π_l.pos, π_l.projs ++ ((if res_l then [PathElem.loan] else []) ++
        (if vis && β_l.isNone then [PathElem.loan] else []))⟩, _, hcore_t, rfl, rfl, ⟨Pi_b ++
          (if res_b then [PathElem.loan] else []), ?_⟩⟩
      change π_l.projs ++ ((if res_l then [PathElem.loan] else []) ++
        (if vis && β_l.isNone then [PathElem.loan] else [])) ++ [PathElem.loan] ++
          (Pi_b ++ (if res_b then [PathElem.loan] else [])) =
        π_l.projs ++ (((if res_l then [PathElem.loan] else []) ++
          (if vis && β_l.isNone then [PathElem.loan] else [])) ++ PathElem.loan ::
            (Pi_b ++ (if res_b then [PathElem.loan] else [])))
      simp

/-! ### Every rule -/

section Rules
variable {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}

/-- A view reset of the same shape: same head and same children. -/
private theorem reset_rfl_m391A {old new : Value} (hh : Value.SameHead_m391A old new)
    (hc : ∀ e, new.childAt e = old.childAt e) : Value.Reset_m391A old new := ⟨hh, hc⟩

/-- **The landing invariant across one `DirectReorgEnd` step** of the phase context `Ξ`, at a
    well-formed state whose entry covers are carried (`hECs`). The customs (cyclic conversions,
    cyclic-set enlargement) are separate lemmas. -/
theorem DirectReorgEnd.landInv_m391A (hEC : ∀ (π : Path) (S : PathElems), EC π → EC (π ++ S))
    {s t : Env} (hwf : Env.WellFormed D Δ Ξ s true) (hΞs : Env.hctx Ξ s = Ξ)
    (hECs : Env.ECAt_m391A Ξ EC s) (hJ : Env.LandInv_m391A D Δ Ξ R EC s)
    (hstep : DirectReorgEnd D Δ Ξ s t) : Env.LandInv_m391A D Δ Ξ R EC t := by
  cases hstep with
  | deadMutBorrow hr hw =>
      rename_i α τ_p_0 τ_p τ_c_0 τ_c v?
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      cases v? with
      | none =>
          have hd : BC.LftDead Ξ α := hv.2.1
          refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_) (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      | some _ =>
          have hd : BC.LftDead Ξ α := hv.2.1
          refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_) (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | pinnedMutBorrowReset hr _ hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_)
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | deadShrBorrow hr hw =>
      rename_i α τ₀ τ v?
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      cases v? with
      | none =>
          have hd : BC.LftDead Ξ α := hv.1
          refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_) (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
      | some _ =>
          have hd : BC.LftDead Ξ α := hv.1
          refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_) (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKeep hr hd _ hw =>
      refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_)
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKill hr hd hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine hJ.leaf hr hw hwf.variantsWf (fun _ => ?_) (fun e => ?_) (fun h => h)
      · simp only [Value.toBC]
        exact .shrBorrow rfl rfl (.deadLe (hd.leDead hv.1)) (.reflOld rfl)
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | shrLoan hr _ hw =>
      exact hJ.reset hr hw hwf.variantsWf Value.shrLoanLow_m391A
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | mutBorrowKeep hr hd _ hw =>
      refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_)
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | fakeMutLoan hr _ hw =>
      refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_)
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | cyclicMutBorrowKeep hr hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_)
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | cyclicMutLoan hr _ hw =>
      exact hJ.reset hr hw hwf.variantsWf Value.cyclicMutLoanLow_m391A
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | resBorrowKeep hr hd _ hw =>
      exact hJ.reset hr hw hwf.variantsWf (Value.resBorrowKeepLow_m391A hd)
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | cyclicResBorrowKeep hr hd _ hw =>
      refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_)
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | @activatedResBorrow π α α' β β' τ_p τ_f v_b hr hα hβ hw =>
      subst hα hβ
      refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_)
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (BC.LftEq.endLifetime _ α).2 (BC.LftEq.endLifetime _ β).1
        (.reflOld rfl) (.reflOld rfl)
  | resLoanKeep hr hd _ hw =>
      exact hJ.reset hr hw hwf.variantsWf (Value.resLoanKeepLow_m391A hd)
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => Value.resLoan_src_m391A e⟩
          fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | @activatedResLoan π α α' β β' τ_p τ_c τ_f v_l hr hα hβ hw =>
      subst hα hβ
      refine hJ.reset hr hw hwf.variantsWf (fun _ => ?_)
        (reset_rfl_m391A ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩ fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      simp only [Value.toBC]
      exact .resLoan rfl rfl (BC.LftEq.endLifetime _ α).1 (BC.LftEq.endLifetime _ β).2
        (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
  | enlargeCyclicSets he => exact hJ.cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he)
  | mutBorrowKill hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      have hJ₁ := hJ.leaf hb hw₀ hwf.variantsWf (fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl))
        (fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun h => h)
      have hl₁ := (hw₀.read_disjoint hdisj).mpr hl
      exact hJ₁.land hEC hl₁ hw₁ (hw₀.variantsWf hwf.variantsWf
        (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
        (Value.giveBackLe_mutLoan_m44 hseq.toBC_latest (hsplit.imp (·.2) (·.2)))
        (.of_noCyc hα₀ rfl rfl)
  | pinnedMutBorrowKill hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      have hJ₁ := hJ.leaf hb hw₀ hwf.variantsWf (fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl))
        (fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun h => h)
      have hl₁ := (hw₀.read_disjoint hdisj).mpr hl
      exact hJ₁.land hEC hl₁ hw₁ (hw₀.variantsWf hwf.variantsWf
        (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
        (Value.giveBackLe_mutLoan_m44 hseq.toBC_latest (hsplit.imp (·.2) (·.2)))
        (.of_noCyc hα₀ rfl rfl)
  | cyclicMutBorrow hb hl hdisj hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      have hJ₁ := hJ.leaf hb hw₀ hwf.variantsWf (fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl))
        (fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun h => h)
      have hl₁ := (hw₀.read_disjoint hdisj).mpr hl
      refine hJ₁.land hEC hl₁ hw₁ (hw₀.variantsWf hwf.variantsWf
        (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) (fun _ => .reflOld (Value.cyclicGiveBackEq_m391A hseq.toBC_latest))
        ⟨trivial, fun ℓ' hℓ ha => ?_, fun _ h => nomatch h⟩
      cases hℓ
      exact Env.cmlNoAbove_m391A hwf hb hdisj
        (ha.back (fun _ _ h => h.cmb) hw₀ hdisj.1)
  | virtualMutLoan hl hα₀ hsplit _ _ hseq hw =>
      exact hJ.land hEC hl hw hwf.variantsWf
        (Value.giveBackLe_virtualMutLoan_m44 hseq.toBC_latest (hsplit.imp (·.2) (·.2)))
        (.of_noCyc hα₀ rfl rfl)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ hseq hβ hv hw =>
      subst hβ hv
      exact hJ.land hEC hl hw hwf.variantsWf (Value.mutReturnLow_m391A hseq.toBC_latest)
        (.of_noCyc hβ₀ rfl rfl)
  | resBorrowActivate hl hb hα₀ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hJ₁ := hJ.write hl hw₀ hwf.variantsWf (fun _ => .reflOld Value.resActLoanEq_m391A) (by
        intro S v hR hrd hp
        obtain ⟨T, -, hT⟩ := Value.wrapRead_m391A hrd hp.1
        cases T with
        | nil =>
            obtain rfl := Read.det hT (.base rfl rfl)
            exact (hJ.cov_at hl hw₀ hwf.variantsWf (fun _ => .reflOld Value.resActLoanEq_m391A) hR
              (.of_noCyc hp.1 rfl rfl)).append hEC S
        | cons e T =>
            obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hT
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
      have hb₁ := (hw₀.read_disjoint hdisj).mpr hb
      exact hJ₁.land hEC hb₁ hw₁
        (hw₀.variantsWf hwf.variantsWf Value.resBorrowActivate_loan_variantsWf)
        (fun _ => .reflOld (Value.resActBorrowEq_m391A hseq.toBC_latest))
        (.of_noCyc hα₀ rfl rfl)
  | cyclicResBorrow hl hb hdisj _ _ hseq hw₀ hw₁ =>
      have hJ₁ := hJ.write hl hw₀ hwf.variantsWf (fun _ => .reflOld Value.cycResLoanEq_m391A) (by
        intro S v hR hrd hp
        cases S with
        | nil =>
            obtain rfl := Read.det hrd (.base rfl rfl)
            rw [Path.append_nil_m391A]
            exact hJ.cov_at hl hw₀ hwf.variantsWf (fun _ => .reflOld Value.cycResLoanEq_m391A) hR
              (.of_noCyc hp.1 rfl rfl)
        | cons e T =>
            obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrd
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.childAt] at hc)
      have hb₁ := (hw₀.read_disjoint hdisj).mpr hb
      refine hJ₁.land hEC hb₁ hw₁ (hw₀.variantsWf hwf.variantsWf Value.VariantsWf.mutLoan)
        (fun _ => .reflOld (by simp [Value.toBC, hseq.toBC_latest]))
        ⟨trivial, (fun _ h => nomatch h), fun ℓ' hℓ ha => ?_⟩
      cases hℓ
      exact Env.crbNoAbove_m391A hwf hl hdisj (ha.back (fun _ _ h => h.crl) hw₀ hdisj.1)
  | mutBorrowCyclic hb hl hα₀ hsplit hwi hw =>
      exact hJ.mutBorrowCyclic hwf hΞs hECs hb hl hα₀ hsplit hwi hw
  | pinnedMutBorrowCyclic hb hl _ hsplit hwi hw =>
      exact hJ.pinnedMutBorrowCyclic hwf hΞs hECs hb hl hsplit hwi hw
  | resBorrowCyclic hl hrb hα₀ hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      exact hJ.resBorrowCyclic hEC hECs hwf.variantsWf hl hrb hα₀ hwi hw

end Rules

/-! ### The batch, the run, DF′ -/

section Run
variable {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}

/-- **The landing invariant across the batch of hard shared borrows** (`ShrEnvEnd`: each step
    writes a dead shared borrow, a leaf, over a shared borrow, lowering its view). -/
theorem Env.LandInv_m391A.shrEnvEnd {Ω Ω' : Env}
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) → BC.LftLe Ξ α (some α₀))
    (hs : ShrEnvEnd Ξ Ω Ω') (h : Env.LandInv_m391A D Δ Ξ R EC Ω) (hvw : Env.VariantsWf D Δ Ω) :
    Env.LandInv_m391A D Δ Ξ R EC Ω' := by
  induction hs with
  | refl => exact h
  | @tail b c hprefix hlast ih =>
      cases hlast with
      | kill hr hd hw =>
          refine ih.leaf hr hw (ShrEnvEnd.variantsWf hprefix hvw) (fun _ => ?_) (fun e => ?_) (fun h => h)
          · simp only [Value.toBC]
            exact .shrBorrow rfl rfl
              (.deadLe (hd.leDead (hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr))))
              (.reflOld rfl)
          · cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- **The landing invariant along a checked run** of the phase context `Ξ`. -/
theorem ReorgEnd.Checked.landInv_m391A (hEC : ∀ (π : Path) (S : PathElems), EC π → EC (π ++ S))
    {Ω_b s : Env} (hs : ReorgEnd.Checked D Δ Ξ Ω_b s)
    (hECrun : ∀ x, ReorgEnd.Checked D Δ Ξ Ω_b x → Env.ECAt_m391A Ξ EC x)
    (h0 : Env.LandInv_m391A D Δ Ξ R EC Ω_b) : Env.LandInv_m391A D Δ Ξ R EC s := by
  induction hs with
  | refl => exact h0
  | @tail b c hpre hlast ih =>
      obtain ⟨hwf, -, hstep, Γ₀, A₀, Ω_r, heq, -⟩ := hlast
      have hΞs : Env.hctx Ξ b = Ξ := by
        rw [heq]
        exact Env.hctx_idem _ _
      exact DirectReorgEnd.landInv_m391A hEC hwf hΞs (hECrun b hpre) ih hstep

end Run

/-- Proof-only (round m391A): **the relevant roots of DF′**: named current-frame roots of the phase
    start that are not endable in the phase context. -/
def ReorgEnd.RelPos_m391A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) (pos : Nat) : Prop :=
  pos < Ω.curFrame.bindings.length ∧
    ∃ (x : String) (r : Value), Ω.curFrame.bindings[pos]? = some (.named x, r) ∧
      ¬ r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)

/-- A landing site is a potential site, at a well-formed state (a broken cycle's partner is unique,
    so not above the site). -/
theorem Env.LandSite_m388A.potSite_m391A {Ξ : BC.LftCtx} {s : Env}
    (hwf : Env.WellFormed D Δ Ξ s true) {π : Path} {v : Value}
    (h : Env.LandSite_m388A Ξ s π v) : Env.PotSite_m391A Ξ s π v := by
  cases v with
  | mutLoan => exact .of_noCyc h rfl rfl
  | virtualMutLoan => exact .of_noCyc h rfl rfl
  | resBorrow => exact .of_noCyc h rfl rfl
  | cyclicResLoan => exact .of_noCyc h rfl rfl
  | cyclicMutLoan =>
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hdisj⟩ := h
      refine ⟨trivial, fun ℓ hℓ => ?_, fun _ h => nomatch h⟩
      cases hℓ
      exact Env.cmlNoAbove_m391A hwf hb hdisj
  | cyclicResBorrow =>
      obtain ⟨π_l, vis, β, τ_f, τs, v_c, hl, hdisj⟩ := h
      refine ⟨trivial, (fun _ h => nomatch h), fun ℓ hℓ => ?_⟩
      cases hℓ
      exact Env.crbNoAbove_m391A hwf hl hdisj
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow | resLoan
  | activatedResLoan | box | adt | variants | bot | fnPtr | ifThenElse => exact h.elim

/-- **DF′ from the landing invariant at the phase start** (round m391A): the invariant is carried
    across the batch and along the run (`Env.LandInv_m391A.shrEnvEnd`,
    `ReorgEnd.Checked.landInv_m391A`; the entry covers are carried by `Env.CoverAt_m380A.shrEnvEnd` /
    `.checked`); at a landing site of a relevant root that is not entry-covered, the invariant's
    cover is a forgettable ancestor-or-self or a source above. -/
theorem ReorgEnd.g19Land_of_landInv_m391A {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hJ0 : Env.LandInv_m391A D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
      (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) Ω) :
    ReorgEnd.G19Land_m388A D Δ Γ Alpha Ω := by
  classical
  intro hinv hgroup hup_live Ω_b s hbatch hs hwfs π v hrd hls hlt hroot hnce
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hEC : ∀ (π : Path) (S : PathElems), ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω π →
      ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω (π ++ S) :=
    fun _ S h => h.append_m388A S
  have hECrun : ∀ x, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      Env.ECAt_m391A (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) x := by
    intro x hx π ⟨Q, P, hπ, hcov, hvis⟩
    obtain ⟨hnodes, -⟩ :=
      Env.CoverAt_m380A.checked hKΞ hx (Env.CoverAt_m380A.shrEnvEnd hKΞ hsb hbatch hcov
        hwfΩ.toWellFormed.variantsWf)
    exact ⟨Q, P, hπ, fun P' => ⟨Q, P', rfl, hcov, hvis⟩, hnodes⟩
  have hJs := ReorgEnd.Checked.landInv_m391A hEC hs hECrun (hJ0.shrEnvEnd hsb hbatch hwfΩ.toWellFormed.variantsWf)
  rcases hJs π v ⟨hlt, hroot⟩ hrd (hls.potSite_m391A hwfs) with h | h | h
  · exact .inl h
  · exact .inr h
  · exact absurd h hnce

/-! ### The invariant at the phase start -/

/-- A non-cyclic potential head has a dead lifetime that is a hard and an own initial lifetime. -/
theorem Value.PotHead_m391A.lft {Ξ : BC.LftCtx} {v : Value} (h : v.PotHead_m391A Ξ)
    (hml : v.cmlId_m391A = none) (hrb : v.crbId_m391A = none) :
    ∃ a, BC.LftDead Ξ (some a) ∧ a ∈ v.hardInitLfts ∧ a ∈ v.ownInitLfts := by
  cases v with
  | mutLoan _ _ α₀ => exact ⟨α₀, h, by simp [Value.hardInitLfts], by simp [Value.ownInitLfts]⟩
  | virtualMutLoan α₀ =>
      exact ⟨α₀, h, by simp [Value.hardInitLfts], by simp [Value.ownInitLfts]⟩
  | resLoan res _ _ _ _ _ _ β₀ =>
      refine ⟨β₀, h, ?_, by simp [Value.ownInitLfts]⟩
      cases res with
      | false => simp [Value.hardInitLfts]
      | true => simp [Value.hardInitLfts]
  | resBorrow _ _ α₀ => exact ⟨α₀, h, by simp [Value.hardInitLfts], by simp [Value.ownInitLfts]⟩
  | cyclicResLoan _ _ _ β₀ =>
      exact ⟨β₀, h, by simp [Value.hardInitLfts], by simp [Value.ownInitLfts]⟩
  | cyclicMutLoan => exact nomatch hml
  | cyclicResBorrow => exact nomatch hrb
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow | activatedResLoan
  | box | adt | variants | bot | fnPtr | ifThenElse => exact h.elim

/-- **The landing invariant at the phase start** (round m391A): from the closed cycles and a cover
    of the dying nodes of the relevant roots (`hcov`: a node other than a mutable borrow, read along
    a path crossing no forgettability source, with a dead hard initial lifetime, is entry-covered
    or below a node whose BC view is forgettable). A node below a source has the source above it;
    a cyclic node of a closed cycle has its partner above it. -/
theorem ReorgEnd.landInv_entry_m391A {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hcc : Ω.ClosedCycles)
    (hcov : ∀ {pos : Nat} {x : String} {u' : Value}, Ω.curFrame.bindings[pos]? = some (.named x, u') →
      ¬ u'.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      ∀ {Pc : PathElems} {c : Value}, Read u' Pc c → u'.ForgetFreeAlong Pc →
      (∃ a, BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) ∧ a ∈ c.hardInitLfts ∧
        a ∈ c.ownInitLfts) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, c ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω ⟨pos, Pc⟩ ∨
        ∃ P₁ P₂ d, Pc = P₁ ++ P₂ ∧ Read u' P₁ d ∧
          ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α inside d.toBC) :
    Env.LandInv_m391A D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
      (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) Ω := by
  intro π v ⟨hlt, x, r, hget, hne⟩ hrd hp
  have hget' : Ω.bindings[π.pos]? = some (.named x, r) := by
    rw [← Env.curFrame_bindings_getElem? hlt]
    exact hget
  have hl : Ω.lookup π.pos = some r := by simp [Env.lookup, hget']
  have hrr : Read r π.projs v := (EnvRead.root_iff_m380A hl).mp hrd
  rcases Read.forgetFree_cover hrr with hff | ⟨Q₁, e₁, R₁, z, c, hP, hz, hzc, -⟩
  · cases hml : v.cmlId_m391A with
    | some ℓ =>
        cases v with
        | cyclicMutLoan vis ℓ' Α_c α τ_f τs =>
            obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := hcc.1 hrd
            exact absurd ⟨π_b, _, hb, rfl, hpre⟩ (hp.2.1 ℓ' rfl)
        | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutBorrow
        | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
        | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
        | cyclicResLoan | box | adt | variants | bot | fnPtr | ifThenElse => exact nomatch hml
    | none =>
        cases hrb : v.crbId_m391A with
        | some ℓ =>
            cases v with
            | cyclicResBorrow ℓ' =>
                obtain ⟨π_l, vis, β, τ_f, τs, v_c, hl', hpre⟩ := hcc.2 hrd
                exact absurd ⟨π_l, _, hl', rfl, hpre⟩ (hp.2.2 ℓ' rfl)
            | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutBorrow
            | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
            | deadShrBorrow | resBorrow | activatedResBorrow | cyclicMutLoan | resLoan
            | activatedResLoan | cyclicResLoan | box | adt | variants | bot | fnPtr | ifThenElse =>
                exact nomatch hrb
        | none =>
            have hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
              rintro ℓ α₀ α τ_p_0 τ_p w rfl
              exact hp.1
            rcases hcov hget hne hrr hff (hp.1.lft hml hrb) hnmb with h | ⟨P₁, P₂, d, hP, hd, hf⟩
            · exact .inr (.inr h)
            · obtain ⟨Α, inside, hf⟩ := hf
              exact .inl ⟨P₁, P₂, d, Α, inside, hP, (EnvRead.root_iff_m380A hl).mpr hd, hf⟩
  · exact .inr (.inl ⟨Q₁, e₁, R₁, z, c, hP, (EnvRead.root_iff_m380A hl).mpr hz, hzc⟩)

/-- A hard initial lifetime of a node with no hard pending lifetime is live. -/
theorem Value.NoHardPendingIn.hardInit_live_m391A {Γ : BC.LftCtx} {v : Value}
    (h : v.NoHardPendingIn Γ) {a : Lifetime} (ha : a ∈ v.hardInitLfts) : BC.LftLive Γ a := by
  cases v with
  | mutLoan =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      exact h.1
  | virtualMutLoan =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      exact h.1
  | resLoan res =>
      cases res with
      | false =>
          simp only [Value.hardInitLfts, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at ha
          subst ha
          exact h.2.1
      | true =>
          simp only [Value.hardInitLfts, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact h.1
          · exact h.2.1
  | resBorrow =>
      simp only [Value.hardInitLfts, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h.1
      · exact h.2.2
  | cyclicResLoan =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      exact h.1
  | cyclicResBorrow =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      exact h
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | activatedResLoan | box | adt | variants | bot | fnPtr | ifThenElse =>
      simp [Value.hardInitLfts] at ha

/-- A hard initial lifetime of a frozen node is frozen. -/
theorem Value.Frozen.hardInit_m391A {Γ : BC.LftCtx} {v : Value} (h : v.Frozen Γ) {a : Lifetime}
    (ha : a ∈ v.hardInitLfts) : a ∈ Γ.frozen := by
  cases v with
  | mutLoan =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      exact h.1
  | virtualMutLoan =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      exact h.1
  | resLoan res =>
      cases res with
      | false =>
          simp only [Value.hardInitLfts, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at ha
          subst ha
          exact h.2.2.1
      | true =>
          simp only [Value.hardInitLfts, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact h.1
          · exact h.2.2.1
  | resBorrow =>
      simp only [Value.hardInitLfts, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h.1
      · exact h.2.2.1
  | cyclicResLoan =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      exact h.1
  | cyclicResBorrow =>
      simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      exact h.1
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | activatedResLoan | box | adt | variants | bot | fnPtr | ifThenElse =>
      simp [Value.hardInitLfts] at ha

end BorrowCheck.LLBCA

end
