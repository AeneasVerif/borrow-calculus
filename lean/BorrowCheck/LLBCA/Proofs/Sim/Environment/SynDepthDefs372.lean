module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OpenRowDefs352

@[expose] public section

/-! # The stored syntactic clauses from a binding offset on, and their per-depth carries (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 3: the Return payload of `outer_mb_syn` /
`outer_nf_syn` as a per-depth body carry). At the return of a call the caller's clauses
(`Env.OuterMbSyn_m353I` and `Env.OuterNFSyn_m349I` at the caller's context) are asked in the frames
below the caller's, which are the frames from depth `2` on of the callee's body. The callee's own
fields gate them at the callee's frozen set, which contains every caller-live lifetime; the
caller's class there (the payload) is carried along the body at the caller's frozen set:

* `Env.MbSynN_m372B n g E Ω` / `Env.NfSynN_m372B n g E Ω`: the clauses from the binding position `n`
  on, with the gate `g` on the subject's lifetime and the hiding chains read in `E` (at
  `n = |Ω.curFrame|` and the stored gates they are the stored clauses);
* `Env.MbSynK_m372B F k Ω` / `Env.NfSynK_m372B F k Ω`: the clauses of the frames from depth `k` on
  (`Call.Env.outOffset k Ω`), at the frozen set `F` (gate `∉ F ∪ reach_Ω(F)`, resp. `∉ F`);
* `Env.SynCarry_m372B B Ω Ω'`: both, from depth `1` on (round m443A; `2` before), for every
  frozen set `F ⊆ B`, carried from `Ω` to `Ω'`.
-/

namespace BorrowCheck.LLBCA

/-- Proof-only (round m372B): **`outer_mb_syn` from the binding position `n` on**, with the gate
    `g` on the borrow's initial lifetime and the hiding chain read in `E`. -/
def Env.MbSynN_m372B (n : Nat) (g : Lifetime → Prop) (E Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    n ≤ i → Ω.bindings[i]? = some (.named x, root) →
    Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (g α₀ → ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E P α₀) ∧
    (∀ a, α = some a → g a → ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E P a)

/-- Proof-only (round m372B): **`outer_nf_syn` from the binding position `n` on**, with gates
    `gL` (landing subjects) and `gR` (`RbNeAt_m402A` subjects) and the hiding chain read in `E`. -/
def Env.NfSynN_m372B (n : Nat) (gL gR : Lifetime → Prop) (E Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
    n ≤ i → Ω.bindings[i]? = some (.named x, root) →
    ((root.LandSubjectAt P a ∧ gL a) ∨ (root.RbNeAt_m402A P a ∧ gR a)) →
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E P a

/-- Proof-only (round m372B): **`outer_mb_syn` in the frames from depth `k` on, at the frozen set
    `F`** (gate `α₀ ∉ F ∪ reach_Ω(F)`, chains read in `Ω`). At `k = 1` and `F = Γ.frozen` it is the
    stored clause `Env.OuterMbSyn_m353I Γ Ω`. -/
def Env.MbSynK_m372B (F : Finset Lifetime) (k : Nat) (Ω : Env) : Prop :=
  Env.MbSynN_m372B (Call.Env.outOffset k Ω) (fun a => a ∉ F ∧ a ∉ Ω.reach F) Ω Ω

/-- Proof-only (round m372B): **`outer_nf_syn` in the frames from depth `k` on, at the frozen set
    `F`** (gate `a ∉ F` on landing subjects, `a ∉ F ∧ a ∉ Ω.reach F` on reserved borrows, chains
    read in `Ω`). At `k = 1` and `F = Γ.frozen` it is the stored clause `Env.OuterNFSyn_m349I Γ Ω`. -/
def Env.NfSynK_m372B (F : Finset Lifetime) (k : Nat) (Ω : Env) : Prop :=
  Env.NfSynN_m372B (Call.Env.outOffset k Ω) (fun a => a ∉ F) (fun a => a ∉ F ∧ a ∉ Ω.reach F) Ω Ω

/-- Proof-only (round m372B): **the per-depth carry of the syntactic clauses** from `Ω` to `Ω'`:
    for every frozen set `F ⊆ B` and every depth from `1` on (round m443A: was `2`), `outer_mb_syn`
    and `outer_nf_syn` at `F`. The body of a call carries it at the caller's live set; the return
    reads it at depth `2` and the caller's frozen set (the caller's clauses in the frames below the
    caller's); round m443A (`reports/bc3-wA-m443.md`): Eval-CallPtr reads it at depth `1` (the
    caller's own frame) at the caller's live set without `γ` (`Call.CallerMbSyn_m443A`). -/
def Env.SynCarry_m372B (B : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  (∀ F, F ⊆ B → ∀ k, Env.MbSynK_m372B F (k + 1) Ω → Env.MbSynK_m372B F (k + 1) Ω') ∧
  (∀ F, F ⊆ B → ∀ k, Env.NfSynK_m372B F (k + 1) Ω → Env.NfSynK_m372B F (k + 1) Ω')

theorem Env.SynCarry_m372B.refl (B : Finset Lifetime) (Ω : Env) : Env.SynCarry_m372B B Ω Ω :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩

theorem Env.SynCarry_m372B.trans {B : Finset Lifetime} {Ω Ω₁ Ω₂ : Env}
    (h₁ : Env.SynCarry_m372B B Ω Ω₁) (h₂ : Env.SynCarry_m372B B Ω₁ Ω₂) :
    Env.SynCarry_m372B B Ω Ω₂ :=
  ⟨fun F hF k h => h₂.1 F hF k (h₁.1 F hF k h), fun F hF k h => h₂.2 F hF k (h₁.2 F hF k h)⟩

theorem Env.SynCarry_m372B.mono {B B' : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.SynCarry_m372B B Ω Ω') (hB : B' ⊆ B) : Env.SynCarry_m372B B' Ω Ω' :=
  ⟨fun F hF k => h.1 F (hF.trans hB) k, fun F hF k => h.2 F (hF.trans hB) k⟩

/-- Proof-only (round m372B): **the per-depth step of the syntactic clauses** from `Ω` to `Ω'`: for
    every frozen set and every depth from `1` on, `outer_mb_syn` and `outer_nf_syn` carried (the
    conjunct of the End exit's step contract, `Env.ExitLiveStepCarryE_m115I`, and of the pass). -/
def Env.SynStep_m372B (Ω Ω' : Env) : Prop :=
  (∀ (F : Finset Lifetime) (k : Nat), Env.MbSynK_m372B F (k + 1) Ω → Env.MbSynK_m372B F (k + 1) Ω') ∧
  (∀ (F : Finset Lifetime) (k : Nat), Env.NfSynK_m372B F (k + 1) Ω → Env.NfSynK_m372B F (k + 1) Ω')

theorem Env.SynStep_m372B.refl (Ω : Env) : Env.SynStep_m372B Ω Ω :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem Env.SynStep_m372B.trans {Ω Ω₁ Ω₂ : Env} (h₁ : Env.SynStep_m372B Ω Ω₁)
    (h₂ : Env.SynStep_m372B Ω₁ Ω₂) : Env.SynStep_m372B Ω Ω₂ :=
  ⟨fun F k h => h₂.1 F k (h₁.1 F k h), fun F k h => h₂.2 F k (h₁.2 F k h)⟩

/-- A per-depth step from depth `1` on is a carry (from depth `1` on, round m443A). -/
theorem Env.SynStep_m372B.toCarry {Ω Ω' : Env} (h : Env.SynStep_m372B Ω Ω') (B : Finset Lifetime) :
    Env.SynCarry_m372B B Ω Ω' :=
  ⟨fun F _ k => h.1 F k, fun F _ k => h.2 F k⟩

end BorrowCheck.LLBCA

end
