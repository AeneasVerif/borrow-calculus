module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19Land391
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.G19Entry384
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynCurDefs537

/-!
# Stage (E): the pinnable subjects of the CallPtr `End {γ}` along the End run (round m447A)

`reports/bc3-wA-m447.md`. Stage (S) (`Call.callPtr_newSubjOffSpine_m443A`) puts no subject of the
CallPtr `End {γ}` (a mutable borrow whose initial lifetime is neither live in the caller's `Γ` nor
reached from it) at a pinnable position of a named caller root at the End's entry, outside the
destination's output. This file carries that fact along the End run as an invariant
(`Env.PinInv_m447A`): every such subject at a pinnable position of a relevant root has a
forgettable ancestor-or-self (`Env.ForgCov_m388A`) or lies below the entry cover of the
destination (`EC`). A position becomes pinnable during the run only by a landing, at a landing site
whose cover DF′ gives (`ReorgEnd.G19LandAt_m391A`); a forgettability source above a site blocks
pinning, so the third landing-cover form of DF′ never covers a pinnable subject.

* `Write.shell_m447A`: a write strictly below a node keeps its pin-blocking and, for a mutable
  borrow, everything but the content;
* `Env.PinInv_m447A.write`: one write, given the subjects at or below it (`hin`), with the three
  forms of `hin`: no subject in the written value (`hin_noSubj`), a view reset (`hin_reset`), a
  landing (`hin_land`);
* `DirectReorgEnd.pinInv_m447A` (every rule), `Env.PinInv_m447A.shrEnvEnd` (the batch),
  `ReorgEnd.Checked.pinInv_m447A` (the run), `ReorgEnd.pinRun_m447A` (with DF′ at every state);
* the B8 hypothesis `ReorgEnd.PinIfHard_m447A` (DF′ and the invariant at the phase start, when a
  named current-frame root is not endable; vacuous at a regular End, `Endable.pinIfHard_m447A`) and
  its use `ReorgEnd.PinIfHard_m447A.run`. The entry at Eval-CallPtr is `Call/Frame/PinEntry447.lean`.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### Shells -/

/-- The pin-blocking of a reserved loan depends only on its `res` flag. -/
theorem Value.resLoan_pinBlocks_m447A {res vis vis' : Bool} {ℓ ℓ' : LoanId}
    {α₀ β₀ α₀' β₀' : Lifetime} {α β α' β' : Option Lifetime} {p f p' f' : BC.Ty}
    {ts ts' : List BC.Ty} {c c' : Value} (K : Lifetime → Prop) :
    (Value.resLoan res ℓ' α₀' α' p' c' vis' β₀' β' f' ts').PinBlocks K ↔
      (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).PinBlocks K := by
  cases res with
  | false => exact Iff.rfl
  | true => exact Iff.rfl

/-- **A write strictly below a node keeps its shell**: its pin-blocking, and, for a mutable
    borrow, its identifier, lifetimes and types. -/
theorem Write.shell_m447A {x n v : Value} {e : PathElem} {T : PathElems}
    (hw : Write x (e :: T) n v) :
    (∀ K, v.PinBlocks K ↔ x.PinBlocks K) ∧
      ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
        v = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → ∃ w', x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w' := by
  cases hw with
  | base hp _ => cases hp
  | derefMutBorrow hv _ ho _ =>
      subst hv ho
      refine ⟨fun _ => Iff.rfl, fun h => ?_⟩
      cases h
      exact ⟨_, rfl⟩
  | resLoan hv _ ho _ =>
      subst hv ho
      exact ⟨fun K => Value.resLoan_pinBlocks_m447A K, fun h => nomatch h⟩
  | var hv _ ho _ | derefBox hv _ ho _ | cyclicMutBorrow hv _ ho _
  | pinnedMutBorrow hv _ ho _ | virtualMutLoan hv _ ho _ | fakeMutLoan hv _ ho _ | bot hv _ ho _
  | deadMutBorrow hv _ ho _ | deadShrBorrow hv _ ho _ | shrLoan hv _ ho _
  | activatedResBorrow hv _ ho _ | activatedResLoan hv _ ho _ | cyclicResLoan hv _ ho _
  | ifThenElse hv _ ho _ | fieldTuple hv _ _ ho _ | fieldAdt hv _ _ ho _ | fieldVariants hv _ _ ho _ =>
      subst hv ho
      exact ⟨fun _ => Iff.rfl, fun h => nomatch h⟩

/-- **A read after a write, not at or below it, pulled back**, with the write strictly below the
    node when it changed. -/
theorem EnvWrite.read_back_shell_m447A {s₁ s₂ : Env} {π_w π : Path} {new v : Value}
    (hw : EnvWrite s₁ π_w new s₂) (hrd : EnvRead s₂ π v) (hn : ¬ π_w.IsPrefix π) :
    ∃ x, EnvRead s₁ π x ∧ (x = v ∨ ∃ (e : PathElem) (T : PathElems), Write x (e :: T) new v) := by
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
              exact ⟨v₁, (EnvRead.root_iff_m380A hl).mpr h₁, .inr ⟨e, T, hw₁⟩⟩
        · exact ⟨v, (EnvRead.root_iff_m380A hl).mpr
            ((hwr.read_disjoint_value ⟨hnP, hRP⟩).mp hr'), .inl rfl⟩
  · exact ⟨v, (hw.read_disjoint (Path.disjoint_of_pos_ne hp)).mp hrd, .inl rfl⟩

/-- **A read before a write, not at or below it, carried forward**, with the write strictly below
    the node when it changed. -/
theorem EnvWrite.read_fwd_shell_m447A {s₁ s₂ : Env} {π_w π : Path} {old new x : Value}
    (hw : EnvWrite s₁ π_w new s₂) (hr : EnvRead s₁ π_w old) (hrd : EnvRead s₁ π x)
    (hn : ¬ π_w.IsPrefix π) :
    ∃ v, EnvRead s₂ π v ∧ (v = x ∨ ∃ (e : PathElem) (T : PathElems), Write x (e :: T) new v) := by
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
          | cons e T => exact ⟨x', (EnvRead.root_iff_m380A hl').mpr hx', .inr ⟨e, T, hwT⟩⟩
  · exact ⟨x, (hw.read_disjoint (Path.disjoint_of_pos_ne hp)).mpr hrd, .inl rfl⟩

/-- A prefix of a prefix of `π` with a path element after it. -/
theorem Path.isPrefix_of_sub_m447A {π_w π : Path} {P₁ P₂ : PathElems} {e : PathElem}
    (hP : π.projs = P₁ ++ e :: P₂) (h : π_w.IsPrefix ⟨π.pos, P₁⟩) : π_w.IsPrefix π := by
  obtain ⟨hp, X, hX⟩ := h
  refine ⟨hp, X ++ e :: P₂, ?_⟩
  change π_w.projs ++ X = P₁ at hX
  rw [hP, ← hX, List.append_assoc]

/-! ### The subjects and the invariant -/

/-- Proof-only (round m447A): **a pinnable subject at `π` of `s`**: a mutable borrow whose initial
    lifetime `α₀` passes the gate `g`, at a path with no `var` step, pinnable for `H α₀` (no node
    strictly above it blocks pinning for those lifetimes, `Value.PinBlocks`). -/
def Env.PinSubj_m447A (g : Lifetime → Prop) (H : Lifetime → Lifetime → Prop) (s : Env)
    (π : Path) : Prop :=
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead s π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ g α₀ ∧ PathElem.var ∉ π.projs ∧
    ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value), π.projs = P₁ ++ e :: P₂ →
      EnvRead s ⟨π.pos, P₁⟩ y → ¬ y.PinBlocks (H α₀)

/-- Proof-only (round m447A): **the pinning invariant of the End run** at `s`: every pinnable
    subject at a position of a relevant root (`R`) has a forgettable ancestor-or-self in the phase
    context `Ξ`, or is entry-covered (`EC`). -/
def Env.PinInv_m447A (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (R : Nat → Prop)
    (EC : Path → Prop) (g : Lifetime → Prop) (H : Lifetime → Lifetime → Prop) (s : Env) : Prop :=
  ∀ π : Path, R π.pos → Env.PinSubj_m447A g H s π → Env.ForgCov_m388A D Δ Ξ s π ∨ EC π

section Inv
variable {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop} {g : Lifetime → Prop}
  {H : Lifetime → Lifetime → Prop}

/-- **A subject at `t` is one at `s`**, given the mutable borrow at `π` at `s` and a forward map of
    the nodes strictly above `π` that keeps their pin-blocking. -/
theorem Env.PinSubj_m447A.back {s t : Env} {π : Path} (h : Env.PinSubj_m447A g H t π)
    (hmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead t π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ (ℓ' : LoanId) (α' : Option Lifetime) (τ_p_0' τ_p' : BC.Ty) (w' : Value),
        EnvRead s π (.mutBorrow ℓ' α₀ α' τ_p_0' τ_p' w'))
    (hfwd : ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value),
      π.projs = P₁ ++ e :: P₂ → EnvRead s ⟨π.pos, P₁⟩ y →
      ∃ y', EnvRead t ⟨π.pos, P₁⟩ y' ∧ ∀ K, y.PinBlocks K → y'.PinBlocks K) :
    Env.PinSubj_m447A g H s π := by
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hg, hvar, hpin⟩ := h
  obtain ⟨ℓ', α', τ_p_0', τ_p', w', hr'⟩ := hmb hr
  refine ⟨ℓ', α₀, α', τ_p_0', τ_p', w', hr', hg, hvar, fun P₁ e P₂ y hP hy hb => ?_⟩
  obtain ⟨y', hy', himp⟩ := hfwd P₁ e P₂ y hP hy
  exact hpin P₁ e P₂ y' hP hy' (himp _ hb)

/-- A subject has no forgettability source above it (every source blocks pinning). -/
theorem Value.pinBlocks_of_source_m447A {y c : Value} {e : PathElem}
    (h : y.forgetSourceAt e = some c) (K : Lifetime → Prop) : y.PinBlocks K := by
  cases y with
  | bot | deadMutBorrow | deadShrBorrow | cyclicResLoan | virtualMutLoan => trivial
  | resLoan res =>
      cases res with
      | false => trivial
      | true => simp [Value.forgetSourceAt] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | box | adt | variants | fnPtr | ifThenElse => simp [Value.forgetSourceAt] at h

/-- **No source lies above a pinnable subject.** -/
theorem Env.SrcAbove_m391A.not_pinSubj_m447A {s : Env} {π : Path} (h : Env.SrcAbove_m391A s π)
    (hs : Env.PinSubj_m447A g H s π) : False := by
  obtain ⟨Q₁, e, R₁, y, c, hπ, hy, hyc⟩ := h
  obtain ⟨-, α₀, -, -, -, -, -, -, -, hpin⟩ := hs
  exact hpin Q₁ e R₁ y hπ hy (Value.pinBlocks_of_source_m447A hyc _)

/-- A landing cover of a pinnable subject is a forgettable ancestor-or-self or an entry cover. -/
theorem Env.LCov_m391A.pin_m447A {s : Env} {π : Path} (h : Env.LCov_m391A D Δ Ξ EC s π)
    (hs : Env.PinSubj_m447A g H s π) : Env.ForgCov_m388A D Δ Ξ s π ∨ EC π := by
  rcases h with h | h | h
  · exact .inl h
  · exact absurd hs fun hs => h.not_pinSubj_m447A hs
  · exact .inr h

/-- **The invariant across one write**, given the subjects at or below the written position
    (`hin`): a subject not at or below it was one before the write (the nodes strictly above the
    write keep their shells), with a cover the write keeps. -/
theorem Env.PinInv_m447A.write {s₁ s₂ : Env} {π_w : Path} {old new : Value}
    (hJ : Env.PinInv_m447A D Δ Ξ R EC g H s₁) (hr : EnvRead s₁ π_w old)
    (hw : EnvWrite s₁ π_w new s₂) (hvw : Env.VariantsWf D Δ s₁)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC)
    (hin : ∀ S : PathElems, R π_w.pos → Env.PinSubj_m447A g H s₂ (π_w ++ S) →
      Env.ForgCov_m388A D Δ Ξ s₂ (π_w ++ S) ∨ EC (π_w ++ S)) :
    Env.PinInv_m447A D Δ Ξ R EC g H s₂ := by
  intro π hR hs
  by_cases hpre : π_w.IsPrefix π
  · obtain ⟨S, rfl⟩ := Path.eq_append_of_isPrefix_m391A hpre
    exact hin S hR hs
  · have hs₁ : Env.PinSubj_m447A g H s₁ π := by
      refine hs.back (fun hr' => ?_) fun P₁ e P₂ y hP hy => ?_
      · obtain ⟨x, hx, h | ⟨e, T, hwx⟩⟩ := hw.read_back_shell_m447A hr' hpre
        · subst h
          exact ⟨_, _, _, _, _, hx⟩
        · obtain ⟨w', rfl⟩ := hwx.shell_m447A.2 rfl
          exact ⟨_, _, _, _, w', hx⟩
      · have hn : ¬ π_w.IsPrefix ⟨π.pos, P₁⟩ := fun h => hpre (Path.isPrefix_of_sub_m447A hP h)
        obtain ⟨y', hy', h | ⟨e', T, hwy⟩⟩ := hw.read_fwd_shell_m447A hr hy hn
        · subst h
          exact ⟨_, hy', fun _ h => h⟩
        · exact ⟨y', hy', fun K hb => (hwy.shell_m447A.1 K).mpr hb⟩
    rcases hJ π hR hs₁ with h | h
    · exact .inl (h.carry_m391A hr hw hvw hlow (Path.not_strict_of_not_prefix_m391A hpre))
    · exact .inr h

/-- **No subject in the written value**: every mutable borrow read in it lies strictly below a
    node of it that blocks pinning for every set. -/
theorem Env.PinInv_m447A.hin_noSubj {s₂ : Env} {π_w : Path} {new : Value}
    (hrw : EnvRead s₂ π_w new)
    (hno : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read new S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value), S = P₁ ++ e :: P₂ ∧
        Read new P₁ y ∧ ∀ K, y.PinBlocks K) :
    ∀ S : PathElems, R π_w.pos → Env.PinSubj_m447A g H s₂ (π_w ++ S) →
      Env.ForgCov_m388A D Δ Ξ s₂ (π_w ++ S) ∨ EC (π_w ++ S) := by
  intro S _ hs
  exfalso
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hrd, -, -, hpin⟩ := hs
  obtain ⟨P₁, e, P₂, y, rfl, hy, hb⟩ := hno S ℓ α₀ α τ_p_0 τ_p w (hrw.below_m391A hrd)
  refine hpin (π_w.projs ++ P₁) e P₂ y ?_ (hrw.extend_m391A hy) (hb _)
  change π_w.projs ++ (P₁ ++ e :: P₂) = π_w.projs ++ P₁ ++ e :: P₂
  rw [List.append_assoc]

/-- A written node that blocks pinning, or a written leaf that is no mutable borrow: no subject
    in the written value. -/
theorem Value.noSubj_of_block_m447A {new : Value}
    (hnmb : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      new ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hblk : (∀ K, new.PinBlocks K) ∨ ∀ e, new.childAt e = none) :
    ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read new S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value), S = P₁ ++ e :: P₂ ∧
        Read new P₁ y ∧ ∀ K, y.PinBlocks K := by
  intro S ℓ α₀ α τ_p_0 τ_p w hr
  cases S with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact absurd rfl (hnmb ℓ α₀ α τ_p_0 τ_p w)
  | cons e T =>
      rcases hblk with hb | hch
      · exact ⟨[], e, T, new, rfl, .base rfl rfl, hb⟩
      · obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
        rw [hch e] at hc
        exact absurd hc (by simp)

/-- A read at or below a same-children write's position before it, carried forward. -/
theorem EnvWrite.read_fwd_at_m447A {s₁ s₂ : Env} {π_w : Path} {old new x : Value}
    (hch : ∀ e, new.childAt e = old.childAt e) (hr : EnvRead s₁ π_w old)
    (hw : EnvWrite s₁ π_w new s₂) {X : PathElems} (hx : EnvRead s₁ (π_w ++ X) x) :
    ∃ v, EnvRead s₂ (π_w ++ X) v ∧ ((X = [] ∧ x = old ∧ v = new) ∨ (X ≠ [] ∧ v = x)) := by
  cases X with
  | nil =>
      have hx' : Read old [] x := hr.below_m391A hx
      obtain rfl := Read.det hx' (.base rfl rfl)
      exact ⟨new, by rw [Path.append_nil_m391A]; exact hw.read_written, .inl ⟨rfl, rfl, rfl⟩⟩
  | cons e T =>
      exact ⟨x, hw.read_written.extend_m391A
        (Read.of_sameChildren_m380A hch (hr.below_m391A hx)),
        .inr ⟨List.cons_ne_nil _ _, rfl⟩⟩

/-- A read at or below a same-children write's position after it, pulled back. -/
theorem EnvWrite.read_back_at_m447A {s₁ s₂ : Env} {π_w : Path} {old new v : Value}
    (hch : ∀ e, new.childAt e = old.childAt e) (hr : EnvRead s₁ π_w old)
    (hw : EnvWrite s₁ π_w new s₂) {X : PathElems} (hv : EnvRead s₂ (π_w ++ X) v) :
    ∃ x, EnvRead s₁ (π_w ++ X) x ∧ ((X = [] ∧ x = old ∧ v = new) ∨ (X ≠ [] ∧ v = x)) := by
  cases X with
  | nil =>
      have hv' : Read new [] v := hw.read_written.below_m391A hv
      obtain rfl := Read.det hv' (.base rfl rfl)
      exact ⟨old, by rw [Path.append_nil_m391A]; exact hr, .inl ⟨rfl, rfl, rfl⟩⟩
  | cons e T =>
      exact ⟨v, hr.extend_m391A
        (Read.of_sameChildren_m380A (fun e => (hch e).symm) (hw.read_written.below_m391A hv)),
        .inr ⟨List.cons_ne_nil _ _, rfl⟩⟩

/-- **A forgettable ancestor-or-self of a position at or below a same-children write is kept by
    it** (a cover node at the written position is lowered, one strictly below it is unchanged). -/
theorem Env.ForgCov_m388A.reset_m447A {s₁ s₂ : Env} {π_w : Path} {old new : Value}
    {S : PathElems} (hch : ∀ e, new.childAt e = old.childAt e) (hr : EnvRead s₁ π_w old)
    (hw : EnvWrite s₁ π_w new s₂) (hvw : Env.VariantsWf D Δ s₁)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC)
    (h : Env.ForgCov_m388A D Δ Ξ s₁ (π_w ++ S)) : Env.ForgCov_m388A D Δ Ξ s₂ (π_w ++ S) := by
  obtain ⟨Q, R', c, Α, inside, hπ, hc, hf⟩ := h
  by_cases hQ : π_w.IsPrefix ⟨(π_w ++ S).pos, Q⟩
  · obtain ⟨X, hX⟩ := Path.eq_append_of_isPrefix_m391A hQ
    rw [hX] at hc
    obtain ⟨c', hc', ⟨-, hco, hcn⟩ | ⟨-, hcc⟩⟩ := hw.read_fwd_at_m447A hch hr hc
    · rw [hco] at hf
      rw [hcn] at hc'
      exact ⟨Q, R', new, Α, inside, hπ, hX ▸ hc', BC.Forgettable.of_subtype (hlow Α) hf⟩
    · rw [hcc] at hc'
      exact ⟨Q, R', c, Α, inside, hπ, hX ▸ hc', hf⟩
  · obtain ⟨c', hc', h | ⟨-, -, hlv⟩⟩ := hw.read_fwd_m391A hr hc hQ
    · subst h
      exact ⟨Q, R', c', Α, inside, hπ, hc', hf⟩
    · exact ⟨Q, R', c', Α, inside, hπ, hc', BC.Forgettable.of_subtype (hlv D Δ Ξ hlow (hvw _ _ hc) Α) hf⟩

/-- **A view reset**: the written node has the old one's children and pin-blocking, and a written
    mutable borrow was one with the same identifier, lifetimes and types. A subject at or below
    the position was one before, with a cover the reset keeps. -/
theorem Env.PinInv_m447A.hin_reset {s₁ s₂ : Env} {π_w : Path} {old new : Value}
    (hJ : Env.PinInv_m447A D Δ Ξ R EC g H s₁) (hr : EnvRead s₁ π_w old)
    (hw : EnvWrite s₁ π_w new s₂) (hvw : Env.VariantsWf D Δ s₁)
    (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC)
    (hch : ∀ e, new.childAt e = old.childAt e) (hpb : ∀ K, new.PinBlocks K ↔ old.PinBlocks K)
    (hmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      new = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ (ℓ' : LoanId) (α' : Option Lifetime) (τ_p_0' τ_p' : BC.Ty) (w' : Value),
        old = .mutBorrow ℓ' α₀ α' τ_p_0' τ_p' w') :
    ∀ S : PathElems, R π_w.pos → Env.PinSubj_m447A g H s₂ (π_w ++ S) →
      Env.ForgCov_m388A D Δ Ξ s₂ (π_w ++ S) ∨ EC (π_w ++ S) := by
  intro S hR hs
  have hs₁ : Env.PinSubj_m447A g H s₁ (π_w ++ S) := by
    refine hs.back (fun hr' => ?_) fun P₁ e P₂ y hP hy => ?_
    · obtain ⟨x, hx, ⟨-, hxo, hvn⟩ | ⟨-, hvx⟩⟩ := hw.read_back_at_m447A hch hr hr'
      · obtain ⟨ℓ', α', τ_p_0', τ_p', w', hw'⟩ := hmb hvn.symm
        rw [hxo, hw'] at hx
        exact ⟨ℓ', α', τ_p_0', τ_p', w', hx⟩
      · rw [← hvx] at hx
        exact ⟨_, _, _, _, _, hx⟩
    · by_cases hQ : π_w.IsPrefix ⟨(π_w ++ S).pos, P₁⟩
      · obtain ⟨X, hX⟩ := Path.eq_append_of_isPrefix_m391A hQ
        rw [hX] at hy
        obtain ⟨y', hy', ⟨-, hyo, hyn⟩ | ⟨-, hyy⟩⟩ := hw.read_fwd_at_m447A hch hr hy
        · rw [hyn] at hy'
          exact ⟨new, hX ▸ hy', fun K hb => (hpb K).mpr (hyo ▸ hb)⟩
        · rw [hyy] at hy'
          exact ⟨y, hX ▸ hy', fun _ h => h⟩
      · obtain ⟨y', hy', h | ⟨e', T, hwy⟩⟩ := hw.read_fwd_shell_m447A hr hy hQ
        · subst h
          exact ⟨_, hy', fun _ h => h⟩
        · exact ⟨y', hy', fun K hb => (hwy.shell_m447A.1 K).mpr hb⟩
  rcases hJ (π_w ++ S) hR hs₁ with h | h
  · exact .inl (h.reset_m447A hch hr hw hvw hlow)
  · exact .inr h

/-- **A landing**: the written position has a landing cover after the write; every subject at or
    below it takes it (a source above blocks pinning). -/
theorem Env.PinInv_m447A.hin_land (hEC : ∀ (π : Path) (S : PathElems), EC π → EC (π ++ S))
    {s₂ : Env} {π_w : Path} (hcov : R π_w.pos → Env.LCov_m391A D Δ Ξ EC s₂ π_w) :
    ∀ S : PathElems, R π_w.pos → Env.PinSubj_m447A g H s₂ (π_w ++ S) →
      Env.ForgCov_m388A D Δ Ξ s₂ (π_w ++ S) ∨ EC (π_w ++ S) :=
  fun S hR hs => ((hcov hR).append hEC S).pin_m447A hs

end Inv

/-! ### The written values of the rules -/

/-- **The wrappers of an activated or cyclic reserved loan** (`activatedResLoan`, then a
    `fakeMutLoan` of no lifetime): a mutable borrow read in the wrapped value lies in its core. -/
theorem Value.wrapReadMB_m447A {b₁ b₂ : Bool} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {core : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α' : Option Lifetime} {τ_p_0' τ_p' : BC.Ty} {w : Value}
    (hr : Read (if b₁ then Value.activatedResLoan α τ_p τ_c β τ_f
        (if b₂ then .fakeMutLoan none core else core)
      else (if b₂ then .fakeMutLoan none core else core)) S (.mutBorrow ℓ α₀ α' τ_p_0' τ_p' w)) :
    ∃ T, S = ((if b₁ then [PathElem.loan] else []) ++ (if b₂ then [PathElem.loan] else [])) ++ T ∧
      Read core T (.mutBorrow ℓ α₀ α' τ_p_0' τ_p' w) := by
  have hfml : ∀ {S : PathElems}, Read (if b₂ then .fakeMutLoan none core else core) S
      (.mutBorrow ℓ α₀ α' τ_p_0' τ_p' w) →
      ∃ T, S = (if b₂ then [PathElem.loan] else []) ++ T ∧
        Read core T (.mutBorrow ℓ α₀ α' τ_p_0' τ_p' w) := by
    intro S hr
    cases b₂ with
    | false => exact ⟨S, rfl, hr⟩
    | true =>
        simp only [↓reduceIte] at hr ⊢
        cases S with
        | nil => exact absurd (Read.det hr (.base rfl rfl)) (fun h => nomatch h)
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
      | nil => exact absurd (Read.det hr (.base rfl rfl)) (fun h => nomatch h)
      | cons e T =>
          obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨T', hT', hr'⟩ := hfml hcT
              exact ⟨T', by simp [hT'], hr'⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- The children of a leaf. -/
theorem Value.leafChild_m447A {n : Value} (h : ∀ e, n.childAt e = none) :
    ∀ e, n.childAt e = none := h

/-- **No subject in the wrapped mutable loan of an activation** (ReservedBorrow-Activate's loan
    side): the core is a leaf that is no mutable borrow. -/
theorem Value.wrapLeaf_noSubj_m447A {b₁ b₂ : Bool} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {core : Value}
    (hnmb : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      core ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) (hch : ∀ e, core.childAt e = none) :
    ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α' : Option Lifetime)
      (τ_p_0 τ_p' : BC.Ty) (w : Value),
      Read (if b₁ then Value.activatedResLoan α τ_p τ_c β τ_f
          (if b₂ then .fakeMutLoan none core else core)
        else (if b₂ then .fakeMutLoan none core else core)) S (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) →
      ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value), S = P₁ ++ e :: P₂ ∧
        Read (if b₁ then Value.activatedResLoan α τ_p τ_c β τ_f
          (if b₂ then .fakeMutLoan none core else core)
        else (if b₂ then .fakeMutLoan none core else core)) P₁ y ∧ ∀ K, y.PinBlocks K := by
  intro S ℓ α₀ α' τ_p_0 τ_p' w hr
  exfalso
  obtain ⟨T, -, hT⟩ := Value.wrapReadMB_m447A hr
  cases T with
  | nil => exact hnmb ℓ α₀ α' τ_p_0 τ_p' w (Read.det hT (.base rfl rfl)).symm
  | cons e T =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hT
      rw [hch e] at hc
      exact absurd hc (by simp)

/-- **No subject in the wrapped value of a cyclic conversion of a reserved loan**: the core blocks
    pinning. -/
theorem Value.wrapBlock_noSubj_m447A {b₁ b₂ : Bool} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {core : Value}
    (hnmb : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      core ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) (hb : ∀ K, core.PinBlocks K) :
    ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α' : Option Lifetime)
      (τ_p_0 τ_p' : BC.Ty) (w : Value),
      Read (if b₁ then Value.activatedResLoan α τ_p τ_c β τ_f
          (if b₂ then .fakeMutLoan none core else core)
        else (if b₂ then .fakeMutLoan none core else core)) S (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) →
      ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value), S = P₁ ++ e :: P₂ ∧
        Read (if b₁ then Value.activatedResLoan α τ_p τ_c β τ_f
          (if b₂ then .fakeMutLoan none core else core)
        else (if b₂ then .fakeMutLoan none core else core)) P₁ y ∧ ∀ K, y.PinBlocks K := by
  intro S ℓ α₀ α' τ_p_0 τ_p' w hr
  obtain ⟨T, rfl, hT⟩ := Value.wrapReadMB_m447A hr
  cases T with
  | nil => exact absurd (Read.det hT (.base rfl rfl)).symm (hnmb ℓ α₀ α' τ_p_0 τ_p' w)
  | cons e T => exact ⟨_, e, T, core, rfl, Value.wrapCore_m391A, hb⟩

/-! ### The cyclic-set enlargement -/

/-- Erasing the cyclic sets keeps the pin-blocking. -/
theorem Value.pinBlocks_erase_m447A (v : Value) (K : Lifetime → Prop) :
    v.eraseCyclicSets.PinBlocks K ↔ v.PinBlocks K := by
  cases v with
  | resLoan res =>
      simp only [Value.eraseCyclicSets]
      exact Value.resLoan_pinBlocks_m447A K
  | bot o =>
      cases o with
      | none => exact Iff.rfl
      | some _ =>
          simp only [Value.eraseCyclicSets]
          exact Iff.rfl
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => exact Iff.rfl
      | some _ =>
          simp only [Value.eraseCyclicSets]
          exact Iff.rfl
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => exact Iff.rfl
      | some _ =>
          simp only [Value.eraseCyclicSets]
          exact Iff.rfl
  | lit | mutLoan | shrBorrow | resBorrow | fnPtr => exact Iff.rfl
  | var | tuple | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | variants | ifThenElse =>
      simp only [Value.eraseCyclicSets]
      exact Iff.rfl

/-- A value erased to an erased mutable borrow is one with the same initial lifetime. -/
theorem Value.mutBorrow_of_erase_m447A {x : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : x.eraseCyclicSets = (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).eraseCyclicSets) :
    ∃ (ℓ' : LoanId) (α' : Option Lifetime) (τ_p_0' τ_p' : BC.Ty) (w' : Value),
      x = .mutBorrow ℓ' α₀ α' τ_p_0' τ_p' w' := by
  cases x with
  | mutBorrow ℓ' α₀' =>
      simp only [Value.eraseCyclicSets, Value.mutBorrow.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ⟨_, _, _, _, _, rfl⟩
  | bot o =>
      cases o with
      | none => simp [Value.eraseCyclicSets] at h
      | some _ => simp [Value.eraseCyclicSets] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.eraseCyclicSets] at h
      | some _ => simp [Value.eraseCyclicSets] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.eraseCyclicSets] at h
      | some _ => simp [Value.eraseCyclicSets] at h
  | lit | var | tuple | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse =>
      simp [Value.eraseCyclicSets] at h

section Inv2
variable {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop} {g : Lifetime → Prop}
  {H : Lifetime → Lifetime → Prop}

/-- **The invariant across a cyclic-set enlargement** (reads correspond up to the cyclic sets,
    which neither pin-blocking nor the BC views see). -/
theorem Env.PinInv_m447A.cyclicSetsEq {s t : Env} (hJ : Env.PinInv_m447A D Δ Ξ R EC g H s)
    (heq : Env.CyclicSetsEq s t) : Env.PinInv_m447A D Δ Ξ R EC g H t := by
  intro π hR hs
  have hs₁ : Env.PinSubj_m447A g H s π := by
    refine hs.back (fun hr' => ?_) fun P₁ e P₂ y _ hy => ?_
    · obtain ⟨x, hx, he⟩ := hr'.cyclicSetsEq heq.symm
      obtain ⟨ℓ', α', τ_p_0', τ_p', w', rfl⟩ := Value.mutBorrow_of_erase_m447A he.symm
      exact ⟨ℓ', α', τ_p_0', τ_p', w', hx⟩
    · obtain ⟨y', hy', he⟩ := hy.cyclicSetsEq heq
      refine ⟨y', hy', fun K hb => ?_⟩
      rw [← Value.pinBlocks_erase_m447A, ← he, Value.pinBlocks_erase_m447A]
      exact hb
  rcases hJ π hR hs₁ with ⟨Q, R', c, Α, inside, hπ, hc, hf⟩ | h
  · obtain ⟨c', hc', hce⟩ := hc.cyclicSetsEq heq
    refine .inl ⟨Q, R', c', Α, inside, hπ, hc', ?_⟩
    rwa [← Value.toBC_eraseCyclicSets c', ← hce, Value.toBC_eraseCyclicSets]
  · exact .inr h

/-! ### Every rule -/

/-- The children of a node rewritten by a view reset. -/
private theorem resetChild_m447A {old new : Value}
    (h : ∀ e, new.childAt e = old.childAt e) : ∀ e, new.childAt e = old.childAt e := h

/-- A leaf of no child. -/
private theorem noChild_m447A {n : Value} (h : ∀ e, n.childAt e = none) :
    (∀ K, n.PinBlocks K) ∨ ∀ e, n.childAt e = none := .inr h

/-- **The pinning invariant across one `DirectReorgEnd` step** of the phase context `Ξ`, at a
    well-formed state, given the landing covers of the state's landing sites (`hDF`, DF′). -/
theorem DirectReorgEnd.pinInv_m447A (hEC : ∀ (π : Path) (S : PathElems), EC π → EC (π ++ S))
    {s t : Env} (hwf : Env.WellFormed D Δ Ξ s true) (hΞs : Env.hctx Ξ s = Ξ)
    (hDF : ∀ (π : Path) (v : Value), EnvRead s π v → Env.LandSite_m388A Ξ s π v → R π.pos →
      Env.LCov_m391A D Δ Ξ EC s π)
    (hJ : Env.PinInv_m447A D Δ Ξ R EC g H s) (hstep : DirectReorgEnd D Δ Ξ s t) :
    Env.PinInv_m447A D Δ Ξ R EC g H t := by
  cases hstep with
  | deadMutBorrow hr hw =>
      rename_i α τ_p_0 τ_p τ_c_0 τ_c v?
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      cases v? with
      | none =>
          have hd : BC.LftDead Ξ α := hv.2.1
          refine hJ.write hr hw hwf.variantsWf (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
            (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      | some _ =>
          have hd : BC.LftDead Ξ α := hv.2.1
          refine hJ.write hr hw hwf.variantsWf (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
            (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | pinnedMutBorrowReset hr _ hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine hJ.write hr hw hwf.variantsWf (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
        (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | deadShrBorrow hr hw =>
      rename_i α τ₀ τ v?
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      cases v? with
      | none =>
          have hd : BC.LftDead Ξ α := hv.1
          refine hJ.write hr hw hwf.variantsWf (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
            (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
      | some _ =>
          have hd : BC.LftDead Ξ α := hv.1
          refine hJ.write hr hw hwf.variantsWf (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
            (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKeep hr hd _ hw =>
      refine hJ.write hr hw hwf.variantsWf (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
        (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (noChild_m447A fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKill hr hd hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine hJ.write hr hw hwf.variantsWf (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
        (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe (hd.leDead hv.1)) (.reflOld rfl)
  | shrLoan hr _ hw =>
      exact hJ.write hr hw hwf.variantsWf Value.shrLoanLow_m391A (hJ.hin_reset hr hw hwf.variantsWf Value.shrLoanLow_m391A
        (resetChild_m447A fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ => Iff.rfl) fun h => nomatch h)
  | @mutBorrowKeep _ ℓ α₀ α τ_p_0 τ_p v_c hr hd _ hw =>
      have hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).toBC := fun _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      exact hJ.write hr hw hwf.variantsWf hlow (hJ.hin_reset hr hw hwf.variantsWf hlow
        (resetChild_m447A fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ => Iff.rfl) fun h => by
          cases h
          exact ⟨_, _, _, _, _, rfl⟩)
  | @fakeMutLoan _ α v hr _ hw =>
      have hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.fakeMutLoan none v).toBC
          (Value.fakeMutLoan α v).toBC := fun _ => by
        simp only [Value.toBC]
        exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
      exact hJ.write hr hw hwf.variantsWf hlow (hJ.hin_reset hr hw hwf.variantsWf hlow
        (resetChild_m447A fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ => Iff.rfl) fun h => nomatch h)
  | cyclicMutBorrowKeep hr hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine hJ.write hr hw hwf.variantsWf (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
        (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | cyclicMutLoan hr _ hw =>
      exact hJ.write hr hw hwf.variantsWf Value.cyclicMutLoanLow_m391A (Env.PinInv_m447A.hin_noSubj
        hw.read_written (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h)
          (noChild_m447A fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
  | resBorrowKeep hr hd _ hw =>
      exact hJ.write hr hw hwf.variantsWf (Value.resBorrowKeepLow_m391A hd) (Env.PinInv_m447A.hin_noSubj
        hw.read_written (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h)
          (noChild_m447A fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
  | cyclicResBorrowKeep hr hd _ hw =>
      refine hJ.write hr hw hwf.variantsWf (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
        (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (noChild_m447A fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | @activatedResBorrow π α α' β β' τ_p τ_f v_b hr hα hβ hw =>
      subst hα hβ
      have hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α
          (Value.activatedResBorrow (Ξ.endLft α) τ_p (Ξ.endLft β) τ_f v_b).toBC
          (Value.activatedResBorrow α τ_p β τ_f v_b).toBC := fun _ => by
        simp only [Value.toBC]
        exact .resBorrow rfl rfl (BC.LftEq.endLifetime _ α).2 (BC.LftEq.endLifetime _ β).1
          (.reflOld rfl) (.reflOld rfl)
      exact hJ.write hr hw hwf.variantsWf hlow (hJ.hin_reset hr hw hwf.variantsWf hlow
        (resetChild_m447A fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ => Iff.rfl) fun h => nomatch h)
  | resLoanKeep hr hd _ hw =>
      exact hJ.write hr hw hwf.variantsWf (Value.resLoanKeepLow_m391A hd) (hJ.hin_reset hr hw hwf.variantsWf
        (Value.resLoanKeepLow_m391A hd)
        (resetChild_m447A fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun K => Value.resLoan_pinBlocks_m447A K) fun h => nomatch h)
  | @activatedResLoan π α α' β β' τ_p τ_c τ_f v_l hr hα hβ hw =>
      subst hα hβ
      have hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α
          (Value.activatedResLoan (Ξ.endLft α) τ_p τ_c (Ξ.endLft β) τ_f v_l).toBC
          (Value.activatedResLoan α τ_p τ_c β τ_f v_l).toBC := fun _ => by
        simp only [Value.toBC]
        exact .resLoan rfl rfl (BC.LftEq.endLifetime _ α).1 (BC.LftEq.endLifetime _ β).2
          (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
      exact hJ.write hr hw hwf.variantsWf hlow (hJ.hin_reset hr hw hwf.variantsWf hlow
        (resetChild_m447A fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ => Iff.rfl) fun h => nomatch h)
  | enlargeCyclicSets he => exact hJ.cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he)
  | @mutBorrowKill _ _ _ vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f _ _ _ _ hb hl hdisj hα₀
      hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      have hlow₀ : ∀ Α', BC.Subtype D Δ.toBC Ξ Α'
          (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none).toBC
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).toBC := fun _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl)
      have hvw₁ := hw₀.variantsWf hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      have hJ₁ := hJ.write hb hw₀ hwf.variantsWf hlow₀ (Env.PinInv_m447A.hin_noSubj hw₀.read_written
        (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
      have hl₁ := (hw₀.read_disjoint hdisj).mpr hl
      have hlow₁ : ∀ Α', BC.Subtype D Δ.toBC Ξ Α'
          (if vis_l then Value.fakeMutLoan α'_l v_f else v_f).toBC
          (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).toBC :=
        Value.giveBackLe_mutLoan_m44 hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      exact hJ₁.write hl₁ hw₁ hvw₁ hlow₁ (Env.PinInv_m447A.hin_land hEC fun hR =>
        ((hDF _ _ hl hα₀ hR).carry hb hw₀ hwf.variantsWf hlow₀ hdisj.not_strict_m391A).carry hl₁ hw₁ hvw₁ hlow₁
          (Path.not_strict_self_m391A _))
  | @pinnedMutBorrowKill _ _ _ vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f _ _ _ _ hb hl
      hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      have hlow₀ : ∀ Α', BC.Subtype D Δ.toBC Ξ Α'
          (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none).toBC
          (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c).toBC := fun _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
      have hvw₁ := hw₀.variantsWf hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      have hJ₁ := hJ.write hb hw₀ hwf.variantsWf hlow₀ (Env.PinInv_m447A.hin_noSubj hw₀.read_written
        (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
      have hl₁ := (hw₀.read_disjoint hdisj).mpr hl
      have hlow₁ : ∀ Α', BC.Subtype D Δ.toBC Ξ Α'
          (if vis_l then Value.fakeMutLoan α'_l v_f else v_f).toBC
          (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).toBC :=
        Value.giveBackLe_mutLoan_m44 hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      exact hJ₁.write hl₁ hw₁ hvw₁ hlow₁ (Env.PinInv_m447A.hin_land hEC fun hR =>
        ((hDF _ _ hl hα₀ hR).carry hb hw₀ hwf.variantsWf hlow₀ hdisj.not_strict_m391A).carry hl₁ hw₁ hvw₁ hlow₁
          (Path.not_strict_self_m391A _))
  | @cyclicMutBorrow _ _ _ vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f _ _ _ _ hb hl
      hdisj hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      have hlow₀ : ∀ Α', BC.Subtype D Δ.toBC Ξ Α'
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC := fun _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
      have hvw₁ := hw₀.variantsWf hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      have hJ₁ := hJ.write hb hw₀ hwf.variantsWf hlow₀ (Env.PinInv_m447A.hin_noSubj hw₀.read_written
        (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
      have hl₁ := (hw₀.read_disjoint hdisj).mpr hl
      have hlow₁ : ∀ Α', BC.Subtype D Δ.toBC Ξ Α'
          (if vis_l then Value.fakeMutLoan α_l v_f else v_f).toBC
          (Value.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs).toBC :=
        fun _ => .reflOld (Value.cyclicGiveBackEq_m391A hseq.toBC_latest)
      exact hJ₁.write hl₁ hw₁ hvw₁ hlow₁ (Env.PinInv_m447A.hin_land hEC fun hR =>
        ((hDF _ _ hl ⟨_, _, _, _, _, _, _, hb, hdisj⟩ hR).carry hb hw₀ hwf.variantsWf hlow₀
          hdisj.not_strict_m391A).carry hl₁ hw₁ hvw₁ hlow₁ (Path.not_strict_self_m391A _))
  | virtualMutLoan hl hα₀ hsplit _ _ hseq hw =>
      exact hJ.write hl hw hwf.variantsWf
        (Value.giveBackLe_virtualMutLoan_m44 hseq.toBC_latest (hsplit.imp (·.2) (·.2)))
        (Env.PinInv_m447A.hin_land hEC fun hR => (hDF _ _ hl hα₀ hR).carry hl hw hwf.variantsWf
          (Value.giveBackLe_virtualMutLoan_m44 hseq.toBC_latest (hsplit.imp (·.2) (·.2)))
          (Path.not_strict_self_m391A _))
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ hseq hβ hv hw =>
      subst hβ hv
      exact hJ.write hl hw hwf.variantsWf (Value.mutReturnLow_m391A hseq.toBC_latest)
        (Env.PinInv_m447A.hin_land hEC fun hR => (hDF _ _ hl hβ₀ hR).carry hl hw hwf.variantsWf
          (Value.mutReturnLow_m391A hseq.toBC_latest) (Path.not_strict_self_m391A _))
  | resBorrowActivate hl hb hα₀ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hvw₁ := hw₀.variantsWf hwf.variantsWf Value.resBorrowActivate_loan_variantsWf
      have hJ₁ := hJ.write hl hw₀ hwf.variantsWf (fun _ => .reflOld Value.resActLoanEq_m391A)
        (Env.PinInv_m447A.hin_noSubj hw₀.read_written
          (Value.wrapLeaf_noSubj_m447A (fun _ _ _ _ _ _ h => nomatch h) fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      have hb₁ := (hw₀.read_disjoint hdisj).mpr hb
      exact hJ₁.write hb₁ hw₁ hvw₁ (fun _ => .reflOld (Value.resActBorrowEq_m391A hseq.toBC_latest))
        (Env.PinInv_m447A.hin_land hEC fun hR =>
          ((hDF _ _ hb hα₀ hR).carry hl hw₀ hwf.variantsWf (fun _ => .reflOld Value.resActLoanEq_m391A)
            hdisj.not_strict_m391A).carry hb₁ hw₁ hvw₁
            (fun _ => .reflOld (Value.resActBorrowEq_m391A hseq.toBC_latest))
            (Path.not_strict_self_m391A _))
  | cyclicResBorrow hl hb hdisj _ _ hseq hw₀ hw₁ =>
      have hvw₁ := hw₀.variantsWf hwf.variantsWf Value.VariantsWf.mutLoan
      have hJ₁ := hJ.write hl hw₀ hwf.variantsWf (fun _ => .reflOld Value.cycResLoanEq_m391A)
        (Env.PinInv_m447A.hin_noSubj hw₀.read_written
          (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (noChild_m447A fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
      have hb₁ := (hw₀.read_disjoint hdisj).mpr hb
      exact hJ₁.write hb₁ hw₁ hvw₁ (fun _ => .reflOld (by simp [Value.toBC, hseq.toBC_latest]))
        (Env.PinInv_m447A.hin_land hEC fun hR =>
          ((hDF _ _ hb ⟨_, _, _, _, _, _, hl, hdisj⟩ hR).carry hl hw₀ hwf.variantsWf
            (fun _ => .reflOld Value.cycResLoanEq_m391A) hdisj.not_strict_m391A).carry hb₁
            hw₁ hvw₁ (fun _ => .reflOld (by simp [Value.toBC, hseq.toBC_latest]))
            (Path.not_strict_self_m391A _))
  | @mutBorrowCyclic _ π_l vis_l ℓ Α_c α₀ α_l _ _ _ _ τ_f τs v_c _ hb hl hα₀ hsplit hwi hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      have hrl : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := by
        obtain ⟨c, hc, hcl⟩ := Read.cons_iff.mp (hb.below_m391A hl)
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcl
      have hlowl := Value.mutLoanCyclicLow_m391A (D := D) (Δ := Δ) (Ξ := Ξ) (α₀ := α₀)
        (Α_c := Α_c) (vis := vis_l) (ℓ := ℓ) (τ_f := τ_f) (τs := τs) (hsplit.imp (·.2) (·.2))
      have hle := hwi.subtype_back_le hrl hlowl ((hwf.variantsWf _ _ hb).child (e := .deref) rfl)
      refine hJ.write hb hw hwf.variantsWf (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
        (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (hle _)
  | pinnedMutBorrowCyclic hb _ _ _ _ hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      refine hJ.write hb hw hwf.variantsWf (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
        (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | @resBorrowCyclic _ _ res_l res_b vis _ ℓ Α_c α₀ α_b β₀ _ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0
      τ_f_b τ_s_l τ_s_b _ _ _ _ _ _ _ hl hrb _ hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hlowl : ∀ Α', BC.Subtype D Δ.toBC Ξ Α' (if res_b then
            Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
              (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
          else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).toBC
          (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC :=
        fun _ => .reflOld Value.resCycBorrowEq_m391A
      have hlow := Value.resCycLoanLow_m391A (res_l := res_l) (vis := vis) (ℓ := ℓ) (Α_c := Α_c)
        (α₀ := α₀) (β₀ := β₀) (α_l := α_l) (β_l := β_l) (τ_p_l := τ_p_l) (τ_f_l := τ_f_l)
        (τ_s_l := τ_s_l)
        (hwi.subtype_back_le hrb hlowl ((hwf.variantsWf _ _ hl).child (e := .loan) rfl))
      exact hJ.write hl hw hwf.variantsWf hlow (Env.PinInv_m447A.hin_noSubj hw.read_written
        (Value.wrapBlock_noSubj_m447A (fun _ _ _ _ _ _ h => nomatch h) fun _ => trivial))

/-! ### The batch, the run -/

/-- **The pinning invariant across the batch of hard shared borrows** (`ShrEnvEnd`: each step
    writes a dead shared borrow, a pinning blocker, over a shared borrow). -/
theorem Env.PinInv_m447A.shrEnvEnd {Ω Ω' : Env}
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) → BC.LftLe Ξ α (some α₀))
    (hs : ShrEnvEnd Ξ Ω Ω') (h : Env.PinInv_m447A D Δ Ξ R EC g H Ω) (hvw : Env.VariantsWf D Δ Ω) :
    Env.PinInv_m447A D Δ Ξ R EC g H Ω' := by
  induction hs with
  | refl => exact h
  | @tail b c hprefix hlast ih =>
      cases hlast with
      | kill hr hd hw =>
          refine ih.write hr hw (ShrEnvEnd.variantsWf hprefix hvw) (fun _ => ?_) (Env.PinInv_m447A.hin_noSubj hw.read_written
            (Value.noSubj_of_block_m447A (fun _ _ _ _ _ _ h => nomatch h) (.inl fun _ => trivial)))
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl
            (.deadLe (hd.leDead (hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr))))
            (.reflOld rfl)

/-- **The pinning invariant along a checked run** of the phase context `Ξ`, given the landing covers
    of the landing sites at every state of the run (`hDF`, DF′). -/
theorem ReorgEnd.Checked.pinInv_m447A (hEC : ∀ (π : Path) (S : PathElems), EC π → EC (π ++ S))
    {Ω_b s : Env} (hs : ReorgEnd.Checked D Δ Ξ Ω_b s)
    (hDF : ∀ x, ReorgEnd.Checked D Δ Ξ Ω_b x → Env.WellFormed D Δ Ξ x true →
      ∀ (π : Path) (v : Value), EnvRead x π v → Env.LandSite_m388A Ξ x π v → R π.pos →
      Env.LCov_m391A D Δ Ξ EC x π)
    (h0 : Env.PinInv_m447A D Δ Ξ R EC g H Ω_b) : Env.PinInv_m447A D Δ Ξ R EC g H s := by
  induction hs with
  | refl => exact h0
  | @tail b c hpre hlast ih =>
      obtain ⟨hwf, -, hstep, Γ₀, A₀, Ω_r, heq, -⟩ := hlast
      have hΞs : Env.hctx Ξ b = Ξ := by
        rw [heq]
        exact Env.hctx_idem _ _
      exact DirectReorgEnd.pinInv_m447A hEC hwf hΞs (hDF b hpre hwf) ih hstep

end Inv2

/-! ### DF′ along the run, the run -/

/-- **DF′ gives the landing covers of the run's landing sites** (round m447A): at a relevant
    position, an entry cover, or DF′'s forgettable ancestor-or-self / source above. -/
theorem ReorgEnd.G19LandAt_m391A.lcov_m447A {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b : Env} (h : ReorgEnd.G19LandAt_m391A D Δ Γ Alpha Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b) :
    ∀ x, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) x true →
      ∀ (π : Path) (v : Value), EnvRead x π v →
      Env.LandSite_m388A (Env.hctx (Γ.kill Alpha) Ω) x π v →
      ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω π.pos →
      Env.LCov_m391A D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω)
        x π := by
  intro x hx hwf π v hrd hls ⟨hlt, hroot⟩
  by_cases hce : ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω π
  · exact .inr (.inr hce)
  · rcases h hbatch hx hwf π v hrd hls hlt hroot hce with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- **Stage (E) along the End run** (round m447A): the pinning invariant at the phase start and DF′
    give it at every state of the checked run from the batch's end. -/
theorem ReorgEnd.pinRun_m447A {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b s : Env}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop}
    (hDF : ReorgEnd.G19LandAt_m391A D Δ Γ Alpha Ω)
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀))
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hs : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (h0 : Env.PinInv_m447A D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
      (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) g H Ω) (hvw : Env.VariantsWf D Δ Ω) :
    Env.PinInv_m447A D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
      (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) g H s :=
  ReorgEnd.Checked.pinInv_m447A (fun _ S h => h.append_m388A S) hs (hDF.lcov_m447A hbatch)
    (h0.shrEnvEnd hsb hbatch hvw)

/-! ### The B8 hypothesis -/

/-- Proof-only (round m447A): **stage (E)'s phase-start facts, when a named current-frame root is
    not endable** in the phase context (the trigger of the G19 slice): DF′, and, for a gate `g`
    covering every hidden lifetime unprotected in `kill(Γ, Α)`, the pinning invariant at the phase
    start (for the chains of the phase start). Vacuous at a regular End
    (`Endable.pinIfHard_m447A`); produced at Eval-CallPtr (`Call.callPtr_pinIfHard_m447A`).
    Round m537A (`reports/bc3-wA-m537.md`, R-COV): also the V1 clauses at the relevant roots with
    the entry cover (`Env.SynPlainR_m537`): `outer_nf_syn`'s form at the dying lifetimes and
    `outer_mb_syn`'s at the gate `g`, carried along the End run by
    `Env.endRunPlainR_m537` (`Call/Frame/SynCurRun537.lean`). -/
def ReorgEnd.PinIfHard_m447A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ReorgEnd.NonEndableCurRoot_m376A D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω →
    ReorgEnd.G19Land_m388A D Δ Γ Alpha Ω ∧
    ∃ g : Lifetime → Prop, (∀ a, a ∈ Ω.hidden → a ∉ Env.prot (Γ.kill Alpha) Ω → g a) ∧
      Env.PinInv_m447A D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
        (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) g (fun α₀ η => η = α₀ ∨ η ∈ Ω.chain α₀) Ω ∧
      Env.SynPlainR_m537 (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
        (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) Value.SubjA_m402A
        (· ∉ (Env.hctx (Γ.kill Alpha) Ω).live) Ω Ω ∧
      Env.SynPlainR_m537 (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
        (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) Value.MbAt_m402A g Ω Ω ∧
      Env.SynPlainR_m537 (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
        (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) Value.MbViewAt_m625A g Ω Ω

/-- **At a regular End stage (E)'s hypothesis is vacuous** (every named current-frame root is
    endable in the phase context, as for `Endable.g19RunIfHard_m384A`). -/
theorem Endable.pinIfHard_m447A {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (h : Endable D Δ (Γ.kill Alpha) Ω) : ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω := by
  rintro ⟨pos, x, r₀, hget, hne⟩
  exfalso
  exact hne (hinv.endable_hctx_m384A hgroup hup_live (List.mem_of_getElem? hget)
    (h (List.mem_of_getElem? hget)))

/-- **Stage (E) at the End run's states, from the B8 hypothesis** (round m447A): when a named
    current-frame root is not endable, every state of the checked run satisfies the pinning
    invariant for a gate covering every hidden lifetime unprotected in `kill(Γ, Α)` at the phase
    start. -/
theorem ReorgEnd.PinIfHard_m447A.run {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b s : Env}
    (h : ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hne : ReorgEnd.NonEndableCurRoot_m376A D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hs : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s) :
    ∃ g : Lifetime → Prop, (∀ a, a ∈ Ω.hidden → a ∉ Env.prot (Γ.kill Alpha) Ω → g a) ∧
      Env.PinInv_m447A D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
        (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) g (fun α₀ η => η = α₀ ∨ η ∈ Ω.chain α₀) s := by
  classical
  obtain ⟨hDF, g, hg, h0, -, -, -⟩ := h hne
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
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
  exact ⟨g, hg, ReorgEnd.pinRun_m447A (hDF hinv hgroup hup_live) hsb hbatch hs h0
    hwfΩ.toWellFormed.variantsWf⟩

end BorrowCheck.LLBCA

end
