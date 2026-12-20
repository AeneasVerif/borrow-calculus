module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynRun402

@[expose] public section

/-! # The V1 clauses at a set of positions, with an entry cover (round m537A)

Proof-only (`reports/bc3-wA-m537.md`). Round m402A carries the V1 clauses (`outer_nf_syn`,
`outer_mb_syn`) along the End run for the bindings from an offset at or above the current frame's
length (`Env.SynRunG_m402A`). Round m537A states them at an arbitrary set `R` of binding positions
(at the CallPtr `End {γ}`: the relevant roots of the caller's current frame), with an entry cover
`EC` (the destination's region): a subject of a lifetime passing the gate is off the folded spine,
chain-landed, or entry-covered (`Env.SynPlainR_m537`), and its run form with the pending exemption
(`Env.SynRunR_m537`). The carry is `Call/Frame/SynCurRun537.lean`.
-/

namespace BorrowCheck.LLBCA

/-- Proof-only (round m537A): **the V1 clause at the positions `R`, with the entry cover `EC`** — at
    a binding of a position in `R`, a subject `S` of a lifetime passing the gate `g` is off the
    binding's folded spine, inside a folded value hiding its chain in `E`, or entry-covered. -/
def Env.SynPlainR_m537 (R : Nat → Prop) (EC : Path → Prop)
    (S : Value → PathElems → Lifetime → Prop) (g : Lifetime → Prop) (E Ω : Env) : Prop :=
  ∀ (i : Nat) (b : BC.Binder) (root : Value) (P : PathElems) (a : Lifetime),
    R i → Ω.bindings[i]? = some (b, root) → S root P a → g a →
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E P a ∨ EC ⟨i, P⟩

/-- Proof-only (round m537A): **the run form of `Env.SynPlainR_m537`** along the End run: free (off
    the folded spine, or pending below a mutable borrow of a dying initial lifetime `dy`),
    chain-landed, or entry-covered. -/
def Env.SynRunR_m537 (R : Nat → Prop) (EC : Path → Prop)
    (S : Value → PathElems → Lifetime → Prop) (g dy : Lifetime → Prop) (E Ω : Env) : Prop :=
  ∀ (i : Nat) (b : BC.Binder) (root : Value) (P : PathElems) (a : Lifetime),
    R i → Ω.bindings[i]? = some (b, root) → S root P a → g a →
    root.FreeP_m402A dy P ∨ root.InsideFoldedHidingChainAlong E P a ∨ EC ⟨i, P⟩

/-- Proof-only (round m537A): **the slot at `π` is free or entry-covered** (when its position is in
    `R`). -/
def Env.SlotFreeR_m537 (R : Nat → Prop) (EC : Path → Prop) (dy : Lifetime → Prop) (Ω : Env)
    (π : Path) : Prop :=
  ∀ (b : BC.Binder) (root : Value), R π.pos → Ω.bindings[π.pos]? = some (b, root) →
    root.FreeP_m402A dy π.projs ∨ EC π

/-- Proof-only (round m537A): **the EC-only pinning invariant** — every pinnable subject at a
    position in `R` is entry-covered (round m447A's `Env.PinInv_m447A` without its forgettable-cover
    disjunct). -/
def Env.PinInvEC_m537 (R : Nat → Prop) (EC : Path → Prop) (g : Lifetime → Prop)
    (H : Lifetime → Lifetime → Prop) (s : Env) : Prop :=
  ∀ π : Path, R π.pos →
    (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead s π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ g α₀ ∧ PathElem.var ∉ π.projs ∧
      ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value), π.projs = P₁ ++ e :: P₂ →
        EnvRead s ⟨π.pos, P₁⟩ y → ¬ y.PinBlocks (H α₀)) →
    EC π

/-- Proof-only: **the view-pinnable EC-only pinning invariant** — every mutable borrow with view
    `some a` passing the gate `g` at a path pinnable for `H a` at a position in `R` is
    entry-covered. -/
def Env.PinInvECV_m625A (R : Nat → Prop) (EC : Path → Prop) (g : Lifetime → Prop)
    (H : Lifetime → Lifetime → Prop) (s : Env) : Prop :=
  ∀ π : Path, R π.pos →
    (∃ (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead s π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ g a ∧ PathElem.var ∉ π.projs ∧
      ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value), π.projs = P₁ ++ e :: P₂ →
        EnvRead s ⟨π.pos, P₁⟩ y → ¬ y.PinBlocks (H a)) →
    EC π

/-- Proof-only (round m537A): **a V1 clause at one binding** (`Value.MbSynV_m443A`'s form for any
    subject kind `S`): a subject of a lifetime passing the gate `g` is off `u`'s folded spine or
    inside a folded value of `u` hiding its chain in `E`. -/
def Value.SynV_m537 (S : Value → PathElems → Lifetime → Prop) (g : Lifetime → Prop) (E : Env)
    (u : Value) : Prop :=
  ∀ (P : PathElems) (a : Lifetime), S u P a → g a →
    ¬ u.FoldedSpineAlong P ∨ u.InsideFoldedHidingChainAlong E P a

/-- **The clause at the positions `R` from the clause at each of their bindings**: the binding
    satisfies it, or it is written at `W` in a binding that does, every extension of `W` being
    entry-covered (the destination of a call). -/
theorem Env.SynPlainR_m537.of_roots_m537 {R : Nat → Prop} {EC : Path → Prop}
    {S : Value → PathElems → Lifetime → Prop} {g : Lifetime → Prop} {E Ω : Env}
    (K : Env.SubjKit_m402A S)
    (hb : ∀ {i : Nat} {b : BC.Binder} {root : Value}, R i → Ω.bindings[i]? = some (b, root) →
      Value.SynV_m537 S g E root ∨ ∃ (u_c : Value) (W : PathElems) (v : Value),
        Value.SynV_m537 S g E u_c ∧ Write u_c W v root ∧ ∀ T, EC ⟨i, W ++ T⟩) :
    Env.SynPlainR_m537 R EC S g E Ω := by
  intro i b root P a hi hget hs hg
  rcases hb hi hget with h | ⟨u_c, W, v, h, hw, hEC⟩
  · rcases h P a hs hg with h1 | h2
    · exact .inl h1
    · exact .inr (.inl h2)
  · by_cases hWP : W <+: P
    · obtain ⟨T, rfl⟩ := hWP
      exact .inr (.inr (hEC T))
    · obtain ⟨old, -, hu, -, -⟩ := Write.split (π₀ := W) (π₁ := []) (by simpa using hw)
      rcases h P a (K.back hu hw hWP hs) hg with hns | hch
      · exact .inl fun hsp => hns (Value.FoldedSpineAlong.write_tuD hsp (Write.reverse_tuD hw hu)
          fun e Y he => hWP ⟨e :: Y, he.symm⟩)
      · exact .inr (.inl (hch.write_tuD hw hWP))

/-- A smaller gate keeps the clause at one binding. -/
theorem Value.SynV_m537.mono {S : Value → PathElems → Lifetime → Prop} {g g' : Lifetime → Prop}
    {E : Env} {u : Value} (h : Value.SynV_m537 S g E u) (hg : ∀ a, g' a → g a) :
    Value.SynV_m537 S g' E u :=
  fun P a hs hg' => h P a hs (hg a hg')

end BorrowCheck.LLBCA

end
