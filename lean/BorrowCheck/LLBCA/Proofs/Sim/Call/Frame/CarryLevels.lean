module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterWalk

/-!
# The frozen sets at frame entries and the per-depth tracked sets of the carries

Proof-only (`reports/bc3-hcs-design-v16.md` §6.7, the v16-review corrections). `Env.KillCarry`
and its components track, at depth `k`, the set `L k` (`L : Nat → Finset Lifetime`). P37a lets
an outer-frame walk cross a mutable borrow of the frame at depth `d` whose initial lifetime was
frozen at the entry of the frame just above it (`Env.frozenAtEntry`). `Env.CarryLevels` makes
such a name untracked at every depth reading that frame
(`Env.CarryLevels.not_mem_of_frozenAtEntry`): this is what `KillCarry.walk` needs from the
levels.

The environment keeps no contexts, so the frozen sets at the frame entries are a parameter
(`Env.EntryFrozen`), indexed by depth (`0` the current frame).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The depth of a binding position: the number of frame markers before it (`0` in the current
    frame). -/
def Env.depthAt : List EnvElem → Nat → Nat
  | [], _ => 0
  | .frame :: es, i => Env.depthAt es i + 1
  | .binding _ _ :: _, 0 => 0
  | .binding _ _ :: es, i + 1 => Env.depthAt es i

/-- The depth of the frame of a binding position of `Ω`. -/
def Env.frameDepth (Ω : Env) (i : Nat) : Nat := Env.depthAt Ω.elems i

/-- Proof-only: the frozen sets at the entries of the frames of a call stack, by depth (`Z d`: the
    names frozen at the entry of the frame at depth `d`). -/
abbrev Env.EntryFrozen := Nat → Finset Lifetime

/-- `freezeall` freezes every live name at a call: the entry frozen sets grow towards the current
    frame. -/
def Env.EntryFrozen.Grows (Z : Env.EntryFrozen) : Prop := ∀ d, Z (d + 1) ⊆ Z d

/-- `frozenAtEntry(Ω, j + 1)` of P37a: for a binding at position `i` of a frame below the current
    one, the names frozen at the entry of the frame just above it. -/
def Env.frozenAtEntry (Z : Env.EntryFrozen) (Ω : Env) (i : Nat) : Finset Lifetime :=
  Z (Ω.frameDepth i - 1)

/-- Proof-only (`reports/bc3-hcs-design-v16.md` §6.7): the depth-`k` tracked set of a carry avoids
    every name frozen at the entry of the frame at depth `k`. The depth-`k` payload reads the
    frames below that frame, and their frozen names never become obligations at its return. -/
def Env.CarryLevels (Z : Env.EntryFrozen) (L : Nat → Finset Lifetime) : Prop :=
  ∀ k, Disjoint (L k) (Z k)

/-- **A name frozen at the entry of the frame above a binding is tracked at no depth reading the
    binding**: at depth `k` the payload reads the frames at depth `k + 1` and below, and the entry
    frozen sets grow towards the current frame. -/
theorem Env.CarryLevels.not_mem_of_frozenAtEntry {Z : Env.EntryFrozen}
    {L : Nat → Finset Lifetime} {Ω : Env} {i k : Nat} {a : Lifetime} (hZ : Z.Grows)
    (hL : Env.CarryLevels Z L) (hk : k + 1 ≤ Ω.frameDepth i)
    (ha : a ∈ Env.frozenAtEntry Z Ω i) : a ∉ L k := by
  have hmono : ∀ n, Z (k + n) ⊆ Z k := by
    intro n
    induction n with
    | zero => exact subset_rfl
    | succ n ih => exact (hZ (k + n)).trans ih
  have hsub : Env.frozenAtEntry Z Ω i ⊆ Z k := by
    unfold Env.frozenAtEntry
    obtain ⟨n, hn⟩ : ∃ n, Ω.frameDepth i - 1 = k + n := ⟨Ω.frameDepth i - 1 - k, by omega⟩
    rw [hn]
    exact hmono n
  exact fun hL' => Finset.disjoint_left.mp (hL k) hL' (hsub ha)

/-- Levels below carry levels are carry levels. -/
theorem Env.CarryLevels.mono {Z : Env.EntryFrozen} {L L' : Nat → Finset Lifetime}
    (hL : Env.CarryLevels Z L) (h : ∀ k, L' k ⊆ L k) : Env.CarryLevels Z L' :=
  fun k => (hL k).mono_left (h k)

/-- **The levels of a callee's body** (`callEntry`, §6.7): `L₀` at its own depth, the caller's
    levels one deeper. They are carry levels for the callee's stack when `L₀` avoids the names
    frozen at the callee's entry. -/
theorem Env.CarryLevels.callEntry {Z : Env.EntryFrozen} {L : Nat → Finset Lifetime}
    {L₀ : Finset Lifetime} {Z₀ : Finset Lifetime} (hL : Env.CarryLevels Z L)
    (h₀ : Disjoint L₀ Z₀) :
    Env.CarryLevels (fun d => Nat.casesOn d Z₀ Z) (fun d => Nat.casesOn d L₀ L) := by
  intro k
  cases k with
  | zero => exact h₀
  | succ k => exact hL k

end BorrowCheck.LLBCA

end
