module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover

/-!
# Heads of nodes across writes; forgettability sources above a site (round m391A)

`reports/bc3-wA-m391.md` (Part B). The landing cover DF′ of the CallPtr `End {γ}`
(`ReorgEnd.G19Land_m388A`, `Call/Frame/G19Run388.lean`) and its run invariant
(`Call/Frame/G19Land391.lean`) read, of a node, only its *head*: whether it is a potential landing
site (`Value.PotHead_m391A`), its cyclic identifiers, and which of its edges are forgettability
sources. A write strictly below a node keeps its head (`Write.sameHead_m391A`). This file also
states the second kind of cover, a forgettability source strictly above a site
(`Env.SrcAbove_m391A`), its carry across a write that is not strictly above the site, and K1 below
it (`Env.srcAbove_killForm_m391A`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### Heads -/

/-- Proof-only (round m391A): **a potential landing site, by its head** in the phase context `Ξ`:
    a mutable or virtual mutable loan with a dead initial lifetime, a reserved loan with a dead
    `β₀` (its activation gives a mutable loan of `β₀`), a reserved borrow with a dead initial
    lifetime, a cyclic reserved loan with a dead `β₀`, and every cyclic mutable loan and cyclic
    reserved borrow (those are potential sites only when their partner is not above them,
    `Env.PotSite_m391A`). -/
def Value.PotHead_m391A (Ξ : BC.LftCtx) : Value → Prop
  | .mutLoan _ _ α₀ _ _ _ => BC.LftDead Ξ (some α₀)
  | .virtualMutLoan α₀ _ _ _ _ => BC.LftDead Ξ (some α₀)
  | .resLoan _ _ _ _ _ _ _ β₀ _ _ _ => BC.LftDead Ξ (some β₀)
  | .resBorrow _ _ α₀ _ _ _ _ _ _ _ => BC.LftDead Ξ (some α₀)
  | .cyclicResLoan _ _ _ β₀ _ _ _ _ => BC.LftDead Ξ (some β₀)
  | .cyclicMutLoan .. => True
  | .cyclicResBorrow .. => True
  | _ => False

/-- The identifier of a cyclic mutable loan. -/
def Value.cmlId_m391A : Value → Option LoanId
  | .cyclicMutLoan _ ℓ _ _ _ _ => some ℓ
  | _ => none

/-- The identifier of a cyclic reserved borrow. -/
def Value.crbId_m391A : Value → Option LoanId
  | .cyclicResBorrow ℓ _ _ _ _ _ _ _ => some ℓ
  | _ => none

/-- The identifier of a cyclic mutable borrow. -/
def Value.cmbId_m391A : Value → Option LoanId
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ _ => some ℓ
  | _ => none

/-- The identifier of a cyclic reserved loan. -/
def Value.crlId_m391A : Value → Option LoanId
  | .cyclicResLoan _ ℓ _ _ _ _ _ _ => some ℓ
  | _ => none

/-- Proof-only (round m391A): **`v` has the head of `x`** — the same potential-site head, cyclic
    identifiers and forgettability-source edges. -/
structure Value.SameHead_m391A (x v : Value) : Prop where
  pot : ∀ Ξ, v.PotHead_m391A Ξ ↔ x.PotHead_m391A Ξ
  cml : v.cmlId_m391A = x.cmlId_m391A
  crb : v.crbId_m391A = x.crbId_m391A
  cmb : v.cmbId_m391A = x.cmbId_m391A
  crl : v.crlId_m391A = x.crlId_m391A
  src : ∀ e, (v.forgetSourceAt e).isSome = (x.forgetSourceAt e).isSome

theorem Value.SameHead_m391A.refl (x : Value) : Value.SameHead_m391A x x :=
  ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- The source edges of a reserved loan depend only on its `res` flag. -/
theorem Value.resLoan_src_m391A {res vis vis' : Bool} {ℓ ℓ' : LoanId}
    {α₀ β₀ α₀' β₀' : Lifetime} {α β α' β' : Option Lifetime} {p f p' f' : BC.Ty}
    {ts ts' : List BC.Ty} {v v' : Value} (e : PathElem) :
    ((Value.resLoan res ℓ' α₀' α' p' v' vis' β₀' β' f' ts').forgetSourceAt e).isSome =
      ((Value.resLoan res ℓ α₀ α p v vis β₀ β f ts).forgetSourceAt e).isSome := by
  cases res with
  | false =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | true =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- **A write strictly below a node keeps its head.** -/
theorem Write.sameHead_m391A {x n v : Value} {e : PathElem} {T : PathElems}
    (hw : Write x (e :: T) n v) : Value.SameHead_m391A x v := by
  cases hw with
  | base hp _ => cases hp
  | var hv _ ho _ | derefBox hv _ ho _ | derefMutBorrow hv _ ho _ | cyclicMutBorrow hv _ ho _
  | pinnedMutBorrow hv _ ho _ | virtualMutLoan hv _ ho _ | fakeMutLoan hv _ ho _ | bot hv _ ho _
  | deadMutBorrow hv _ ho _ | deadShrBorrow hv _ ho _ | shrLoan hv _ ho _
  | activatedResBorrow hv _ ho _ | activatedResLoan hv _ ho _ | cyclicResLoan hv _ ho _
  | ifThenElse hv _ ho _ =>
      subst hv ho
      refine ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e' => ?_⟩
      cases e' with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | resLoan hv _ ho _ =>
      subst hv ho
      exact ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e' => Value.resLoan_src_m391A e'⟩
  | fieldTuple hv _ _ ho _ | fieldAdt hv _ _ ho _ | fieldVariants hv _ _ ho _ =>
      subst hv ho
      refine ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, fun e' => ?_⟩
      cases e' with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-! ### Reads across a write -/

/-- **A read after a write, not at or below it, pulled back** (in a value): unchanged beside the
    write; strictly above it, a node with the same head. -/
theorem Write.read_back_m391A {u u' new v : Value} {P X : PathElems}
    (hw : Write u P new u') (hr : Read u' X v) (hn : ¬ P <+: X) :
    ∃ x, Read u X x ∧ (x = v ∨ (X <+: P ∧ Value.SameHead_m391A x v)) := by
  by_cases hRP : X <+: P
  · obtain ⟨T, hT⟩ := hRP
    cases T with
    | nil =>
        rw [List.append_nil] at hT
        exact absurd ⟨[], by rw [List.append_nil, hT]⟩ hn
    | cons e T =>
        rw [← hT] at hw
        obtain ⟨v₁, v₁', h₁, hw₁, hw₀⟩ := Write.split hw
        obtain rfl := Read.det hw₀.readback hr
        exact ⟨v₁, h₁, .inr ⟨⟨e :: T, hT⟩, hw₁.sameHead_m391A⟩⟩
  · exact ⟨v, (hw.read_disjoint_value ⟨hn, hRP⟩).mp hr, .inl rfl⟩

/-- **A read before a write, not at or below it, carried forward** (in a value): unchanged beside
    the write; strictly above it, a node with the same head whose BC view a lowering write lowers. -/
theorem Write.read_fwd_m391A {u u' old new x : Value} {P X : PathElems}
    (hw : Write u P new u') (hro : Read u P old) (hrx : Read u X x) (hn : ¬ P <+: X) :
    ∃ v, Read u' X v ∧ (v = x ∨ (X <+: P ∧ Value.SameHead_m391A x v ∧
      ∀ (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx),
        (∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) → x.VariantsWf D Δ.toBC →
        ∀ Α, BC.Subtype D Δ.toBC Ξ Α v.toBC x.toBC)) := by
  have hns : ¬ ∃ e T, X = P ++ e :: T := fun ⟨e, T, h⟩ => hn ⟨e :: T, h.symm⟩
  obtain ⟨x', hx', h | ⟨T, hT, hwT⟩⟩ := Write.read_fwd_m380A hw hrx hns
  · exact ⟨x', hx', .inl h⟩
  · cases T with
    | nil =>
        rw [List.append_nil] at hT
        exact absurd ⟨[], by rw [List.append_nil, hT]⟩ hn
    | cons e T =>
        have hxo : Read x (e :: T) old := by
          rw [hT] at hro
          obtain ⟨m, hm, hmT⟩ := Read.split hro
          obtain rfl := Read.det hm hrx
          exact hmT
        exact ⟨x', hx', .inr ⟨⟨e :: T, hT.symm⟩, hwT.sameHead_m391A,
          fun _ _ _ hlow hxv => hwT.subtype_back_le hxo hlow hxv⟩⟩

/-- The root of a position after a write there. -/
theorem EnvWrite.lookup_self_m391A {s₁ s₂ : Env} {π_w : Path} {u u' : Value}
    (hl : s₁.lookup π_w.pos = some u) (hΩ : s₂ = s₁.update π_w.pos u') :
    s₂.lookup π_w.pos = some u' := by
  rw [hΩ]
  exact Env.lookup_update_self hl

/-- **A read after a write, not at or below it, pulled back**: unchanged beside the write; strictly
    above it, a node with the same head. -/
theorem EnvWrite.read_back_m391A {s₁ s₂ : Env} {π_w π : Path} {new v : Value}
    (hw : EnvWrite s₁ π_w new s₂) (hrd : EnvRead s₂ π v) (hn : ¬ π_w.IsPrefix π) :
    ∃ x, EnvRead s₁ π x ∧ (x = v ∨ (π.IsPrefix π_w ∧ Value.SameHead_m391A x v)) := by
  by_cases hp : π_w.pos = π.pos
  · cases hw with
    | @base u u' hl hwr hΩ =>
        have hl' : s₂.lookup π_w.pos = some u' := EnvWrite.lookup_self_m391A hl hΩ
        rw [hp] at hl hl'
        have hr' : Read u' π.projs v := (EnvRead.root_iff_m380A hl').mp hrd
        have hnP : ¬ π_w.projs <+: π.projs := fun h => hn ⟨hp, h⟩
        by_cases hRP : π.projs <+: π_w.projs
        · obtain ⟨T, hT⟩ := hRP
          cases T with
          | nil =>
              rw [List.append_nil] at hT
              exact absurd ⟨[], by rw [List.append_nil, hT]⟩ hnP
          | cons e T =>
              rw [← hT] at hwr
              obtain ⟨v₁, v₁', h₁, hw₁, hw₀⟩ := Write.split hwr
              obtain rfl := Read.det hw₀.readback hr'
              exact ⟨v₁, (EnvRead.root_iff_m380A hl).mpr h₁,
                .inr ⟨⟨hp.symm, ⟨e :: T, hT⟩⟩, hw₁.sameHead_m391A⟩⟩
        · exact ⟨v, (EnvRead.root_iff_m380A hl).mpr
            ((hwr.read_disjoint_value ⟨hnP, hRP⟩).mp hr'), .inl rfl⟩
  · exact ⟨v, (hw.read_disjoint (Path.disjoint_of_pos_ne hp)).mp hrd, .inl rfl⟩

/-- **A read before a write, not at or below it, carried forward**: unchanged beside the write;
    strictly above it, a node with the same head whose BC view is lowered by a lowering write. -/
theorem EnvWrite.read_fwd_m391A {s₁ s₂ : Env} {π_w π : Path} {old new x : Value}
    (hw : EnvWrite s₁ π_w new s₂) (hr : EnvRead s₁ π_w old) (hrd : EnvRead s₁ π x)
    (hn : ¬ π_w.IsPrefix π) :
    ∃ v, EnvRead s₂ π v ∧ (v = x ∨ (π.IsPrefix π_w ∧ Value.SameHead_m391A x v ∧
      ∀ (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx),
        (∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) → x.VariantsWf D Δ.toBC →
        ∀ Α, BC.Subtype D Δ.toBC Ξ Α v.toBC x.toBC)) := by
  by_cases hp : π_w.pos = π.pos
  · cases hw with
    | @base u u' hl hwr hΩ =>
        have hl' : s₂.lookup π_w.pos = some u' := EnvWrite.lookup_self_m391A hl hΩ
        have hro : Read u π_w.projs old := (EnvRead.root_iff_m380A hl).mp hr
        rw [hp] at hl hl'
        have hrx : Read u π.projs x := (EnvRead.root_iff_m380A hl).mp hrd
        have hnP : ¬ π_w.projs <+: π.projs := fun h => hn ⟨hp, h⟩
        have hns : ¬ ∃ e T, π.projs = π_w.projs ++ e :: T := fun ⟨e, T, h⟩ =>
          hnP ⟨e :: T, h.symm⟩
        obtain ⟨x', hx', h | ⟨T, hT, hwT⟩⟩ := Write.read_fwd_m380A hwr hrx hns
        · exact ⟨x', (EnvRead.root_iff_m380A hl').mpr hx', .inl h⟩
        · cases T with
          | nil =>
              rw [List.append_nil] at hT
              exact absurd ⟨[], by rw [List.append_nil, hT]⟩ hnP
          | cons e T =>
              have hxo : Read x (e :: T) old := by
                rw [hT] at hro
                obtain ⟨m, hm, hmT⟩ := Read.split hro
                obtain rfl := Read.det hm hrx
                exact hmT
              exact ⟨x', (EnvRead.root_iff_m380A hl').mpr hx',
                .inr ⟨⟨hp.symm, ⟨e :: T, hT.symm⟩⟩, hwT.sameHead_m391A,
                  fun _ _ _ hlow hxv => hwT.subtype_back_le hxo hlow hxv⟩⟩
  · exact ⟨x, (hw.read_disjoint (Path.disjoint_of_pos_ne hp)).mpr hrd, .inl rfl⟩

/-! ### Paths -/

/-- A path is not strictly below itself. -/
theorem Path.not_strict_self_m391A (π : Path) :
    ¬ ∃ e T, π.pos = π.pos ∧ π.projs = π.projs ++ e :: T := by
  rintro ⟨e, T, -, h⟩
  have := congrArg List.length h
  simp at this

/-- A path disjoint from a write's is not strictly below it. -/
theorem Path.Disjoint.not_strict_m391A {π_w π : Path} (h : Path.Disjoint π_w π) :
    ¬ ∃ e T, π.pos = π_w.pos ∧ π.projs = π_w.projs ++ e :: T := by
  rintro ⟨e, T, hp, hq⟩
  exact h.1 ⟨hp.symm, ⟨e :: T, hq.symm⟩⟩

/-- A path that the write's path is no prefix of is not strictly below it. -/
theorem Path.not_strict_of_not_prefix_m391A {π_w π : Path} (h : ¬ π_w.IsPrefix π) :
    ¬ ∃ e T, π.pos = π_w.pos ∧ π.projs = π_w.projs ++ e :: T := by
  rintro ⟨e, T, hp, hq⟩
  exact h ⟨hp.symm, ⟨e :: T, hq.symm⟩⟩

/-! ### A forgettability source above a site -/

/-- Proof-only (round m391A): **a forgettability source strictly above `π` in `s`** (the second
    kind of landing cover of DF′, `ReorgEnd.G19Land_m388A`). -/
def Env.SrcAbove_m391A (s : Env) (π : Path) : Prop :=
  ∃ (Q₁ : PathElems) (e : PathElem) (R₁ : PathElems) (y c : Value),
    π.projs = Q₁ ++ e :: R₁ ∧ EnvRead s ⟨π.pos, Q₁⟩ y ∧ y.forgetSourceAt e = some c

/-- A source above a site is one above every extension of it. -/
theorem Env.SrcAbove_m391A.append {s : Env} {π : Path} (h : Env.SrcAbove_m391A s π)
    (S : PathElems) : Env.SrcAbove_m391A s (π ++ S) := by
  obtain ⟨Q₁, e, R₁, y, c, hπ, hy, hyc⟩ := h
  exact ⟨Q₁, e, R₁ ++ S, y, c, by
    change π.projs ++ S = _
    rw [hπ]
    simp, hy, hyc⟩

/-- **A source above a site is kept by a write that is not strictly above the site.** -/
theorem Env.SrcAbove_m391A.carry {s₁ s₂ : Env} {π_w π : Path} {old new : Value}
    (h : Env.SrcAbove_m391A s₁ π) (hw : EnvWrite s₁ π_w new s₂) (hr : EnvRead s₁ π_w old)
    (hns : ¬ ∃ e T, π.pos = π_w.pos ∧ π.projs = π_w.projs ++ e :: T) :
    Env.SrcAbove_m391A s₂ π := by
  obtain ⟨Q₁, e, R₁, y, c, hπ, hy, hyc⟩ := h
  have hn : ¬ π_w.IsPrefix ⟨π.pos, Q₁⟩ := by
    rintro ⟨hp, X, hX⟩
    change π_w.pos = π.pos at hp
    change π_w.projs ++ X = Q₁ at hX
    apply hns
    cases X with
    | nil =>
        rw [List.append_nil] at hX
        exact ⟨e, R₁, hp.symm, by rw [hπ, hX]⟩
    | cons e' X =>
        exact ⟨e', X ++ e :: R₁, hp.symm, by rw [hπ, ← hX]; simp⟩
  obtain ⟨v, hv, h | ⟨-, hsh, -⟩⟩ := hw.read_fwd_m391A hr hy hn
  · subst h
    exact ⟨Q₁, e, R₁, v, c, hπ, hv, hyc⟩
  · have hs := hsh.src e
    rw [hyc] at hs
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨Q₁, e, R₁, v, c', hπ, hv, hc'⟩

/-- **K1 below a source** (as in `Env.forgCover_killForm_m388A`): at a state of the run, a mutable
    borrow read below a forgettability source has its kill-step at its view. -/
theorem Env.srcAbove_killForm_m391A {Ξ : BC.LftCtx} {t : Env}
    (hft : Env.StateFactsM21 D Δ Ξ t) {π : Path} (h : Env.SrcAbove_m391A t π) {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead t (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  obtain ⟨hwf, -, hid, -, -⟩ := hft
  obtain ⟨Q₁, e, R₁, y, c, hπ, hy, hyc⟩ := h
  obtain ⟨b, root, hget, hrd⟩ := EnvRead.iff_bindings.mp hr
  obtain ⟨b', root', hget', hry⟩ := EnvRead.iff_bindings.mp hy
  change t.bindings[π.pos]? = _ at hget
  change t.bindings[π.pos]? = _ at hget'
  rw [hget] at hget'
  cases hget'
  have hsrc : root.SourceOnPath_m369I (π ++ S).projs :=
    ⟨Q₁, e, R₁ ++ S, y, c, by
      change π.projs ++ S = _
      rw [hπ]
      simp, hry, hyc⟩
  have hk := Env.killForm_sourceOnPath_m369I hwf hget hsrc hrd
  rw [hid] at hk
  exact hk

end BorrowCheck.LLBCA

end
